-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.FinSum
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Panels
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-!
# Summing the leaks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RC

/-- All branches over a finite set of primes. -/
def branches (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma (fun _ => Finset.univ)

@[simp] theorem mem_branches (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ branches K s ↔ v.1 ∈ s := by
  simp [branches]

end RC
namespace Venue
variable (V : Venue K R) (weight : ∀ v, wt v = (Module.finrank ℚ K : ℝ)⁻¹)

def share (v : FinPlace K) {X : H.Obj} (U T : X.Sub) : G.R :=
  ((V.panel v X).image U).leak ((V.panel v X).image T)

include weight in
theorem st_share (v : FinPlace K) {X : H.Obj} {U T : X.Sub} {r : ℝ}
    (h : HasSt (V.leak v X U T) r) : HasSt (V.share v U T) (wt v * r) := by
  have g := (HasSt.ofReal G (wt v)).mul h
  rw [leak,← mul_assoc,weight] at g
  have z : (Module.finrank ℚ K : G.R) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [St.cast_inv, St.cast_natCast,inv_mul_cancel₀ z,one_mul,← weight v] at g
  exact g

variable {X : Nat.Primes → H.Obj}

theorem sum_share (s : Finset Nat.Primes) (U T : ∀ p, (X p).Sub) :
    ∑ v ∈ branches K s, V.share v (U v.1) (T v.1) =
    ∑ p ∈ s, (U p).leak (T p) := by
  rw [branches,Finset.sum_sigma]
  exact Finset.sum_congr rfl fun p _ => (V.panels p).sum_leak (U p) (T p)

include weight in
theorem st_sum_leak (s : Finset Nat.Primes) (U T : ∀ p, (X p).Sub) {r : FinPlace K → ℝ}
    (h : ∀ v ∈ branches K s, HasSt (V.leak v (X v.1) (U v.1) (T v.1)) (r v)) :
    HasSt (∑ p ∈ s, (U p).leak (T p)) (∑ v ∈ branches K s, wt v * r v) := by
  rw [← V.sum_share s]
  exact st_sum _ fun v hv => V.st_share weight v (h v hv)


/-- Partial sum estimate used for rebate under truncation at finite depth. -/
theorem le_sum_leak (s : Finset (FinPlace K)) (U T : ∀ p, (X p).Sub)
    {r : FinPlace K → ℝ}
    (h : ∀ v ∈ s, ∃ x : G.R, x ≤ V.share v (U v.1) (T v.1) ∧ HasSt x (wt v * r v)) :
    ∃ F : Finset Nat.Primes, G.ofReal (∑ v ∈ s, wt v * r v) ≤ₐ[2]
      ∑ p ∈ F, (U p).leak (T p) := by
  classical
  refine ⟨s.image Sigma.fst, ?_⟩
  choose! x le st using h
  have hx : ∑ v ∈ s, x v ≤ ∑ p ∈ s.image Sigma.fst, (U p).leak (T p) := by
    rw [← V.sum_share]
    refine (Finset.sum_le_sum le).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => HX.Obj.Sub.leak_nonneg ..))
    intro v hv
    exact (mem_branches ..).mpr (Finset.mem_image_of_mem _ hv)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := ∑ v ∈ s, wt v * r v
   let q4 := ∑ p ∈ Finset.image Sigma.fst s, Obj.Sub.leak (U p) (T p)
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Scale.ofReal G q3 - q4
   let q9 := max q8 0
   let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
   let q11 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => ∑ i ∈ s, x i - EmbedStd.up q3) (Tropic.fork q7 1 (fun h => Tropic.Step.one q7) fun h => q9)) (Tropic.fork q7 3 (fun h =>
                                      q10) (Tropic.fork q7 4 (fun h => q8) fun h => q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Scale.ofReal G q3) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q9 q8) fun h => Tropic.Step.zero q7))
     (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 (∑ v ∈ s, x v) q4) fun h => ∑ v ∈ s, x v) (Tropic.fork q7 11 (fun h => EmbedStd.up q3) fun h => Tropic.Op.sub q7 (EmbedStd.up q3) (Scale.ofReal G q3)))) }
   have q12 := Tropic.spot_intro q7 q11 7 (Tropic.Op.sub q7 q9 q8) 25 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q7 q11 4 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q9 25 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
   have q14 := Tropic.spot_intro q7 q11 8 (Tropic.Step.zero q7) 25 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 3 q10 25 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q7 q11 2 q9 25 rfl rfl) (Tropic.Op.subRow q7 q9 (Tropic.Step.zero q7))
   have q16 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q8 _ (@Tropic.spot_intro q7 _ 4 q8 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 5 q4 25 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ q4))) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 6 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 11 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q11 _ _ (@Tropic.spot_intro q7 q11 9 _ 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q11 5 q4 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 10 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ q4)) _ q18
   have q20 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q7))
   let q24 := Tropic.Step.two q7
   have q29 := Tropic.Lin.ofGood _ _ false q9 false _ _ q14 rfl
   have q32 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have q40 := Tropic.spot_intro q7 q11 12 (Tropic.Op.sub q7 (EmbedStd.up q3) (Scale.ofReal G q3)) 25 rfl rfl
   have q41 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@EmbedStd.residue G q3))
   have q43 := Tropic.spot_intro q7 q11 9 (Tropic.Op.sub q7 (∑ v ∈ s, x v) q4) 25 rfl rfl
   have q44 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (∑ v ∈ s, x v) q4)) (Tropic.Op.leSub q7 (∑ v ∈ s, x v) q4) hx
   have q55 := Tropic.spot_intro q7 q11 1 (Tropic.Step.one q7) 25 rfl rfl
   have q58 := Tropic.spot_intro q7 q11 0 (∑ i ∈ s, x i - EmbedStd.up q3) 25 rfl rfl
   have q59 := @Iff.mp _ (¬Tropic.Cmp q7 q24 (Tropic.Step.one q7) (∑ i ∈ s, x i - EmbedStd.up q3)) (@Iff.refl _) (@st_sum _ _ _ _ q6 _ _ _ _ st)
   have q60 := Tropic.checked q7 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q62 := fun (q1 : ¬AlmostLE 2 (Scale.ofReal G q3) q4) => have q26 := (fun (q25 : ¬Tropic.Cmp q7 q24 (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) (@Tropic.Step.cmp_z q7 q24 _ _ (@Iff.mp _ _ (@Iff.refl _) (@st_sum _ _ _ _ q6 _ s x _ st))) :); have q34 := (fun (q23 : ¬Tropic.Cmp q7 q24 q9 q10) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q11 3 q10 25 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q29 (Tropic.Pack.spot (Nat.pow 25 3)) q28 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q7 q11 _ q9 _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q30 :); (Tropic.Lin.finish q7 q11 false q9 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q11 2 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
     (Nat.pow 25 3)))) q31 0 q32 q27 :) :); have q37 := (fun (q22 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => have q35 := (Tropic.Op.maxComp q7 q8 (Tropic.Step.zero q7) q22 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q27 q35 :) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q12 q38) :); have q50 := (fun (q47 : Tropic.Good q7 true true q10) =>
     have q48 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q8 (Tropic.Step.zero q7)) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q48 :) :); have q52 := (fun (q5 : ¬Tropic.Promo q7 false q10
     (∑ i ∈ s, x i - EmbedStd.up q3)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.Lin.ofNotPromo q7 q11 q10 _ _ _ (@Tropic.spot_intro q7 q11 0 _ 25 rfl rfl) q5) (Tropic.Pack.spot (Nat.pow 25 12))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q40 q41) :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q43 q44) _ q42 :); have q46 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q20 _ q39) _ q45 :); (Tropic.Lin.finish q7 q11 true q10 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q7 _ 3 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 12))))) q46 0
     (@Tropic.checked q7 q11 _ 25 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 :);
     have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q7 q11 2 q9 25 rfl rfl) (Classical.byContradiction q26) (@Tropic.Step.cmp_z q7 q24 _ _ (@Iff.mp _ _ (@Iff.refl _) (@st_sum _ _ _ _ q6 _ s x _ st)))
     (Tropic.Mag.rootMark q7 q24) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q7 q11 q24 _ (@Tropic.Mag.weak q7 q11 q24 q24 q9 _ (Tropic.spot_intro q7 q11 2 q9 25 rfl rfl) q10 _
     (Tropic.spot_intro q7 q11 3 q10 25 rfl rfl) (Classical.byContradiction q34) q27 (Tropic.Mag.rootMark q7 q24)) _ (@Tropic.Mag.weak q7 q11 q24 q24 q10 _ (Tropic.spot_intro q7 q11 3 q10 25 rfl rfl) _ _
     (@Tropic.spot_intro q7 q11 0 _ 25 rfl rfl) q53 q54 (Tropic.Mag.rootMark q7 q24))) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _ q55 q59 (Tropic.Step.cmp_link _ q24 _ _ q53 q54) _ q57 q60 :); (Tropic.Mag.finish _ _ q61 :)
   exact Classical.byContradiction q62)

end OAI.NumberTheory.ShaFiniteness.Venue
