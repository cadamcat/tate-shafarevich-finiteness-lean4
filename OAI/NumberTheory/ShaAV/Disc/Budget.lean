-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Smooth.System
public import OAI.NumberTheory.ShaAV.Disc.Defs
public import OAI.NumberTheory.ShaAV.Metric.API

/-!
# Disc constants

A budget at one world collects bounds on finitely many coefficients and
archimedean losses. Budgets always exist. If the data is algebraic they
can moreover be taken to form an adelic slack.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)
open Filter OAI.NumberTheory.ShaFiniteness

namespace SAV.AV.Params

variable {X : AV} {p : X.Params} {x : X}

/-- Budget at one world. -/
structure Budget (s : p.System x) (w : World) (C : ℝ) : Prop where
  reg : p.Reg x
  one : 1 ≤ C
  eight : w.loss 8 ≤ C
  g : w.loss (Fintype.card (Fin X.g)) ≤ C
  card : w.loss (Fintype.card X.ι) ≤ C
  mat : ∀ a j, w.v (p.mat a j) ≤ C
  aff : ∀ j, w.v (X.aff x X.den j) ≤ C
  den : w.v (X.coord x X.den) ≤ C
  A : ∀ j a, w.v (s.A j a) ≤ C
  q : ∀ j d, w.v ((s.q j).coeff d) ≤ C
  qcard : ∀ j, w.loss (s.q j).support.card ≤ C
  slack : X.slack w ≤ C
  add_card : ∀ i j, w.loss (X.addPoly i j).support.card ≤ C

private theorem eventually_budget
    {s : p.System x} (hr : p.Reg x) {F : Amb} (hp : p.Defined F) (hx : X.Rat F x)
    (hA : ∀ j a, s.A j a ∈ F) (hq : ∀ j d, (s.q j).coeff d ∈ F)
    {I J : Type*} (W : I → World) (C : J → I → ℝ) (l : Filter J)
    (hs : ∀ c : Slack, ∀ᶠ k in l, ∀ i, c (W i) ≤ C k i)
    (hv : ∀ z ∈ F, ∀ᶠ k in l, ∀ i, (W i).v z ≤ C k i) :
    ∀ᶠ k in l, ∀ i, Budget s (W i) (C k i) := by
  have hl (r : ℝ) : ∀ᶠ k in l, ∀ i, (W i).loss r ≤ C k i :=
    (hs (Slack.arch r)).mono fun k h i => (Slack.loss_le_arch _ _).trans (h i)
  have hqcard := eventually_all.mpr fun j => hl (s.q j).support.card
  have hadd := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    hl (X.addPoly i j).support.card
  have hmat := eventually_all.mpr fun a => eventually_all.mpr fun j => hv _ (hp a j)
  have ha := eventually_all.mpr fun j => hv (X.aff x X.den j) (F.div_mem (hx j) (hx _))
  have hA' := eventually_all.mpr fun j => eventually_all.mpr fun a => hv _ (hA j a)
  have hq' := eventually_all.mpr fun j =>
    eventually_all.mpr fun d : (s.q j).support => hv _ (hq j d)
  filter_upwards [hl 8, hl (Fintype.card (Fin X.g)), hl (Fintype.card X.ι),
      hmat, ha, hv _ (hx X.den), hA', hq', hqcard, hs X.slack, hadd] with
    k h8 hg hc hm ha hd hA hq hqc hsl had i
  have hone := (X.slack.one_le _).trans (hsl i)
  refine ⟨hr, hone, h8 i, hg i, hc i, fun a j => hm a j i, fun j => ha j i, hd i,
    fun j a => hA j a i, ?_, fun j => hqc j i, hsl i, fun j j' => had j j' i⟩
  intro j d
  by_cases h : (s.q j).coeff d = 0
  · rw [h, map_zero]
    exact zero_le_one.trans hone
  exact hq j ⟨d, MvPolynomial.mem_support_iff.mpr h⟩ i

theorem exists_budget (s : p.System x) (hr : p.Reg x) (w : World) :
    ∃ C, Budget s w C := by
  obtain ⟨C, hC⟩ := (eventually_budget (s := s) hr (F := ⊤) (fun _ _ => trivial)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ : Unit => w) (fun k _ => k) atTop
    (fun c => (eventually_ge_atTop (c w)).mono fun _ h _ => h)
    (fun z _ => (eventually_ge_atTop (w.v z)).mono fun _ h _ => h)).exists
  exact ⟨C, hC ()⟩

theorem exists_adelic_budget
    {s : p.System x} (hr : p.Reg x) (hp : p.Defined alg) (hx : X.Rat alg x)
    (hA : ∀ j a, s.A j a ∈ alg) (hq : ∀ j d, (s.q j).coeff d ∈ alg) :
    ∃ C : Slack, ∀ w, Budget s w (C w) := by
  refine (eventually_budget hr hp hx hA hq id Slack.toFun atTop
    (fun c => eventually_ge_atTop c) ?_).exists
  intro z hz
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v hz
  exact (eventually_ge_atTop c).mono fun _ h w => (hc w).trans (h w)

/-- Radius at which we solve the polynomial system. -/
@[expose] noncomputable def solveRadius (C : ℝ) : ℝ := (C ^ 5)⁻¹

/-- Final radius. -/
@[expose] noncomputable def discRadius (C : ℝ) : ℝ := (C ^ 20)⁻¹

lemma solveRadius_eq (C : ℝ) : solveRadius C = (C ^ 5)⁻¹ := rfl
lemma discRadius_eq (C : ℝ) : discRadius C = (C ^ 20)⁻¹ := rfl

namespace Budget

variable {s : p.System x} {w : World} {C : ℝ} (h : Budget s w C)
include h

set_option maxRecDepth 20000 in
lemma two : w.loss 2 ≤ C := by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 := World.loss w 2
                                let q4 := Real.log q3
                                have q5 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log C)
                                let q6 := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log C)
                                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                let q8 := World.loss w 8
                                let q9 := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                                let q10 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9610792967) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                  (nat_lit 8) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => q6) fun (h : Nat) => Real.log C)
                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => q4) fun (h : Nat) =>
                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5)
                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => Real.log q8) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000)
                                  (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => Real.log
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) =>
                                  OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q9) fun (h : Nat) => q9)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12)
                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (fun (h : Nat) =>
                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat
                                  (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69314) q9)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q9)
                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 100000) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale (nat_lit 69315) q9)) fun
                                  (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 2)))))
                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (fun
                                  (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8))) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat (nat_lit 8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) =>
                                  OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log q9)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16) (fun
                                  (h : Nat) => Real.log q9) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9))))))
                                have q11 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 0 q6 9610792967 rfl rfl
                                have q12 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 1 (Real.log C) 9610792967 rfl rfl
                                have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 2 q4 9610792967 rfl rfl
                                have q14 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q5
                                have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q14
                                have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q15 50000
                                have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 4 (Real.log q8) 9610792967 rfl rfl
                                have q18 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log C)
                                have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 3 _ 9610792967 rfl rfl) _ _ q12 _ _ q17 q18
                                have q20 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q19 50000
                                have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q20
                                have q22 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 7 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q9) 9610792967 rfl rfl
                                have q23 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 5 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) 9610792967 rfl rfl
                                have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q9)
                                have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 9 _ 9610792967 rfl rfl) _ _ q22 _ _ q23 q24
                                have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q25
                                have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q26 69315
                                have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q10 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q10 _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 7 _ 9610792967 rfl rfl) q9 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 8 q9 9610792967 rfl rfl) 1 69314
                                  (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q9 69314)) 69315) _ q27
                                have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q10 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q10 _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 5 _ 9610792967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 6 _ 9610792967 rfl rfl) 1 100000
                                  (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row _ 100000))) _ q28
                                have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q29
                                have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q10 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q10 _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 10 _ 9610792967 rfl rfl) q9 _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 8 q9 9610792967 rfl rfl) 1 69315
                                  (@OAI.NumberTheory.RankCircuits.Mist.Rule.scale_row q9 69315))) 69314
                                have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 10 (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q9) 9610792967 rfl rfl
                                have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69315 q9)
                                have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 11 _ 9610792967 rfl rfl) _ _ q32 _ _ q23 q33
                                have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q34 69314
                                have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ q35
                                have q37 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 13 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)) 9610792967 rfl rfl
                                have q38 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))
                                have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 14 _ 9610792967 rfl rfl) _ _ q37 _ _ q17 q38
                                have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q39
                                have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q40 50000
                                have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q10 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q10 _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 13 _ 9610792967 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 6 _ 9610792967 rfl rfl) 1 3
                                  (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_power 0 3)) 50000) _ q41
                                have q43 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 6 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)) 9610792967 rfl rfl
                                have q44 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))
                                have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 12 _ 9610792967 rfl rfl) _ _ q43 _ _ q13 q44
                                have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q45 50000
                                have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ q42
                                have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q47
                                have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q48
                                have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ q49
                                have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q8 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8)
                                have q53 := Iff.refl (¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))
                                have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 16 (Real.log q9) 9610792967 rfl rfl
                                have q56 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log q9)
                                have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 15 _ 9610792967 rfl rfl) _ _ q55 _ _ q13 q56
                                have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)
                                have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 17 _ 9610792967 rfl rfl) _ _ q55 _ _ q17 q58
                                have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q59
                                have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q57 _ q60
                                have q62 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q10 _ q15 _ q19) _ q61
                                have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ q62
                                have q64 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q8 q9
                                have q70 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                have q72 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q8 C
                                have q73 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 C)) q72
                                  (eight h)
                                have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 q9
                                have q85 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 17 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                  (Real.log q9)) 9610792967 rfl rfl
                                have q92 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q3 C
                                have q106 := OAI.NumberTheory.RankCircuits.Mist.Rule.pos_nat 6
                                have q113 := fun (q111 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 100000 (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) (OAI.NumberTheory.RankCircuits.Mist.Rule.scale 69314 q9))) =>
                                  OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_lower (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q111)
                                have q114 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 9 _ 9610792967 rfl rfl) (Classical.byContradiction q113)
                                have q115 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 9)) q114 69315
                                have q118 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 11 _ 9610792967 rfl rfl)
                                  (@OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ OAI.NumberTheory.RankCircuits.Mist.Rule.log_two_upper)
                                have q119 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 11))) q118 69314
                                have q120 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2)
                                have q129 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q10 14 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                  (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) 9610792967 rfl rfl
                                have q143 := fun (q1 : ¬q3 ≤ C) => have q94 := (fun (q91 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) => have q93 := (@Iff.mpr _
                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 C)) q92 q91 :);
                                  (q1 q93 :) :); have q101 := (fun (q54 : ¬¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w)) => have q66 := (fun (q65 : q8 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w)) => q54
                                  (And.right q65) :); have q67 := (OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 8) q66 :); have q68 := (@Iff.mp (q8 = 1)
                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8 q9)) q64
                                  (And.left q67) :); have q69 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q68 :); have q71 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q8 q9 false q69 q70 :);
                                  have q74 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q8 C false q73 q71 :); have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 3 _ 9610792967 rfl rfl) q74 :); have q76 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q63
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 3))) q75 :); have q79 := (fun (q78 : q3 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra
                                  (World.v w)) => q54 (And.right q78) :); have q80 := (OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 2) q79 :); have q81 := (@Iff.mp (q3 = 1)
                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3 q9)) q77
                                  (And.left q80) :); have q82 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q81 :); have q83 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit
                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log q9)) true q82 :); have q84 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 15 _ 9610792967 rfl rfl) q83 :); have q86 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q68 :);
                                  have q87 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                  (Real.log q9)) false q86 :); have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q85 q87 :); have q89 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 15))) q84 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 17)) q88 :);
                                  have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q76 _ q89 :); have q98 := (fun (q95 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true C) =>
                                  have q96 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q8 C true q73 q95 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q8 q9 false q69 q70 q96 :) :);
                                  have q99 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q3 C false q94 q98 :); (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q10 true q6 true
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 0)) q11 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 1)))
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 1)))
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 4))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 15))
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 2))))
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                  (Nat.pow 9610792967 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                  (Nat.pow 9610792967 4))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 3)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 17)))) q90 0
                                  (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q10 _ 9610792967 rfl rfl) q99 :) :); have q103 := (fun (q52 : ¬(q8 = 8 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q102 := (And.right
                                  (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 8) q52) :); (Iff.mp q53 (Classical.byContradiction q101) q102 :) :); have q104 := (@Iff.mp (q8 = 8)
                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q8
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) q51 (And.left (Classical.byContradiction q103)) :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q104 :);
                                  have q107 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q8 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q105 q106 :);
                                  have q108 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q8 C false q73 q107 :); have q109 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 3 _ 9610792967 rfl rfl) q108 :); have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 3))) q109 50000 :); have q116 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q110 _ q115 :);
                                  have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q50 _ q116 :); have q123 := (fun (q121 : ¬(q3 = 2 ∧ ¬OAI.NumberTheory.RankCircuits.Mist.Ultra (World.v w))) => have q122 := (And.right
                                  (@OAI.NumberTheory.RankCircuits.Tropic.Op.orElim _ _ (World.loss_cases w 2) q121) :); (Iff.mp q53 (Classical.byContradiction q101) q122 :) :); have q124 := (@Iff.mp (q3 = 2)
                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q3
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) q120 (And.left (Classical.byContradiction q123)) :); have q125 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q124 :);
                                  have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 (Real.log
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 2))) true q125 :); have q127 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _
                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q10 12 _ 9610792967 rfl rfl) q126 :); have q128 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 12))) q127 50000 :); have q130 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_eq _ _ q104 :);
                                  have q131 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8)
                                  (Real.log (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8))) false q130 :); have q132 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q6 _ _ _ q129 q131 :);
                                  have q133 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 14)) q132 50000 :);
                                  have q134 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q128 _ q133 :); have q135 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q119 _ q134 :);
                                  have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q117 _ q135 :); have q140 := (fun
                                  (q137 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true C) => have q138 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q8 C true q73 q137 :);
                                  (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q8 (OAI.NumberTheory.RankCircuits.Mist.Rule.nat 8) false q105 q106 q138 :) :);
                                  have q141 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q3 C false q94 q140 :);
                                  (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q10 true q6 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 0))
                                     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 9610792967 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 2))))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 4)))) 50000)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 5)) 1)
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 6)) 100000))))
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 7)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 8)) 69314))) 69315) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 9))
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 5))))) 69315)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 10)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 8)) 69315)))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 5)))) 69314)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 12))
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 2)))) 50000)
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 13)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 6)) 3))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 14))
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 4))))) 50000))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 3))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                     (Nat.pow 9610792967 9)) 69315))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 11))) 69314) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 12))) 50000) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 9610792967 14)) 50000)))) q136 49999 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q10 _ 9610792967 rfl rfl) q141 :)
                                exact Classical.byContradiction q143)

lemma pos : 0 < C := zero_lt_one.trans_le h.one

lemma solve_pos : 0 < solveRadius C := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
                                           have q3 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                           have q4 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q3 true true
                                           have q5 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                                           have q7 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                                             (solveRadius C)
                                           have q11 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                           have q12 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q11 (one h)
                                           have q15 := fun (q1 : ¬0 < solveRadius C) => have q9 := (fun (q6 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (solveRadius C)) =>
                                             have q8 := (@Iff.mpr (0 < solveRadius C) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (solveRadius C)) q7 q6 :); (q1 q8 :) :); have q10 := (@Iff.mp
                                             (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (solveRadius C))
                                             (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                             (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q5 (Classical.byContradiction q9) :); have q13 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                             (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q12 (Iff.mp q2 (Iff.mp q4 q10)) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q13 :)
                                           exact Classical.byContradiction q15)

lemma disc_pos : 0 < discRadius C := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit C
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 19 rfl
                                         have q3 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit C (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20) 10 rfl
                                         have q4 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                         have q5 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q4 true true
                                         have q6 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (discRadius_eq C)
                                         have q8 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (discRadius C)
                                         have q15 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C
                                         have q16 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C)) q15 (one h)
                                         have q19 := fun (q1 : ¬0 < discRadius C) => have q10 := (fun (q7 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (discRadius C)) => have q9 := (@Iff.mpr
                                           (0 < discRadius C) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (discRadius C)) q8 q7 :); (q1 q9 :) :); have q11 := (@Iff.mp
                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (discRadius C))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                           (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) q6 (Classical.byContradiction q10) :);
                                           have q12 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q3 (Iff.mp q5 q11) :); have q13 := (@Iff.mp
                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))
                                           (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false C) q2 q12 :);
                                           have q14 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit C true q13 :); have q17 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn
                                           (OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit) C true q16 q14 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q17 :)
                                         exact Classical.byContradiction q19)

lemma disc_le_solve : discRadius C ≤ solveRadius C := by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := discRadius C
                                                          let q3 := solveRadius C
                                                          have q4 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)
                                                          let q5 := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q3)
                                                          let q6 := OAI.NumberTheory.RankCircuits.Tropic.Step.one OAI.NumberTheory.RankCircuits.Mist.kit
                                                          let q7 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 117)
                                                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                            (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => q5) fun (h : Nat) => Real.log q3)
                                                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => Real.log q2)
                                                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) =>
                                                            OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) fun (h : Nat) => Real.log C)))
                                                            (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
                                                            (nat_lit 5) (fun (h : Nat) => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 20))) fun (h : Nat) => Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C
                                                            (nat_lit 20))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) =>
                                                            OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9)
                                                            (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C (nat_lit 5))) fun (h : Nat) => Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C
                                                            (nat_lit 5)))))))
                                                          have q8 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 0 q5 117 rfl rfl
                                                          have q9 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 1 (Real.log q3) 117 rfl rfl
                                                          have q10 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 2 (Real.log q2) 117 rfl rfl
                                                          have q11 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q4
                                                          have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q11
                                                          have q13 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 3
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) 117 rfl rfl
                                                          have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 4 (Real.log C) 117 rfl rfl
                                                          have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 5 (Real.log q6) 117 rfl rfl
                                                          have q16 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)
                                                          have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q7
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) (Real.log C)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 3)) q13
                                                            (Real.log C) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 4)) q14 (Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 5)) q15 q16
                                                          have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes OAI.NumberTheory.RankCircuits.Mist.kit q7 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 4)))
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 5)))) q17 15
                                                          have q19 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q18
                                                          have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 6 (Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20)) 117 rfl rfl
                                                          have q21 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 20
                                                          have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q20 _ _ q14 _ _ q21
                                                          have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q7 _
                                                            (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q7 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q7 7 _ 117 rfl rfl) _ _ q20 _ _
                                                            (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q7 8 _ 117 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)))
                                                          have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q19 _ q23
                                                          have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 7 (Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 20))) 117 rfl rfl
                                                          have q26 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (discRadius_eq C)
                                                          have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q10 _ _ q25 q26
                                                          have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q27
                                                          have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q28 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q7 _
                                                            (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q7 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q7 9 _ 117 rfl rfl) _ _ q14 1 5
                                                            (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow C 5)))
                                                          have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 10 (Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) 117 rfl rfl
                                                          have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 9 (Real.log
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)) 117 rfl rfl
                                                          have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q7 8
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 117 rfl rfl
                                                          have q33 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5)
                                                          have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33
                                                          have q35 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log _ _ (solveRadius_eq C)
                                                          have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ _ _ _ q9 _ _ q30 q35
                                                          have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q36
                                                          have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q37
                                                          have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q38
                                                          have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q39
                                                          have q41 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q6) false Real.log_one
                                                          have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 q41
                                                          have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times OAI.NumberTheory.RankCircuits.Mist.kit q7 true q5 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 5)) q42 15
                                                          have q44 := OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one OAI.NumberTheory.RankCircuits.Mist.kit
                                                          have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q6 C
                                                          have q46 := @Iff.mp (1 ≤ C) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q6 C)) q45 (one h)
                                                          have q47 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q6 C false q46 q44
                                                          have q48 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q13 q47
                                                          have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                            (Nat.pow 117 3))) q48 15
                                                          have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q7 true q5 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 5)) 15) q43 (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 3))) 15) q49
                                                          have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q40 _ q50
                                                          have q53 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q3
                                                          have q57 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_odd OAI.NumberTheory.RankCircuits.Mist.kit C
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5) 2 rfl true
                                                          have q58 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))
                                                          have q59 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ q58 true true
                                                          have q60 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (solveRadius_eq C)
                                                          have q64 := fun (q56 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) => have q61 := (@Iff.mp
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3)
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit C 5))) q60 q56 :); have q62 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q6 C true q46
                                                            (Iff.mp q57 (Iff.mp q59 q61)) :); (OAI.NumberTheory.RankCircuits.Tropic.Step.pos_one _ q62 :)
                                                          have q67 := fun (q1 : ¬q2 ≤ q3) => have q55 := (fun (q52 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q3)) => have q54 := (@Iff.mpr _
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q3)) q53 q52 :); (q1 q54 :) :);
                                                            have q65 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q2 q3 false q55 q64 :);
                                                            (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q7 true q5 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 0))
                                                               (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 117 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 0))
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                               (Nat.pow 117 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 4)))
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 5)))) 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 6)) 1)
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 4)) 20)))
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 6)))
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                               (Nat.pow 117 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 9)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 4)) 5))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                               (Nat.pow 117 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 8))))
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 1)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 10))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 5)) 15) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 117 3))) 15))) q51 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q7 _ 117 rfl rfl) q65 :)
                                                          exact Classical.byContradiction q67)

lemma relax {u : ℝ} (hu : u < discRadius C) : u < solveRadius C :=
  hu.trans_le h.disc_le_solve

end Budget

end SAV.AV.Params
