-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.NSA.RTrop
public import OAI.NumberTheory.RankCircuits.Cash.NSA
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic

namespace OAI.NumberTheory.RankCircuits.NSA

namespace XRTrop

open Tropic Tropic.X

@[expose] public section
noncomputable section

abbrev k : Kit := ⟨ℝˢ⟩

def discrete : Grid k :=
  Grid.lattice k (hintCastHom ℝ).range (by
    rintro _ ⟨n,rfl⟩
    change (0 < (n:ℝˢ) → 1 ≤ (n:ℝˢ)) ∧ ((n:ℝˢ) < 0 → (n:ℝˢ) ≤ -1)
    (suffices q0 : ∀ (x3 : ℤ), @And ((@LT.lt ℝ _ 0 (Int.cast x3)) → @LE.le ℝ _ 1 (Int.cast x3)) ((@LT.lt ℝ _ (Int.cast x3) 0) → @LE.le ℝ _ (Int.cast x3) (-1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q9 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg 1) _ q9 :); have q21 := (fun
          (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hintCast._proof_1 ℝ Real.instIntCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q2 i)) q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-1) _ (fun i =>
          -1) q12 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q12 (@Transfer.tr_std q1 ℝ 0) :);
          have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q18 := (Transfer.tr_and _ _ _ _ (Transfer.tr_arrow _ _ _ _ q8 q11) (Transfer.tr_arrow _ _ _ _ q17 q15) :); have q20 := (Transfer.finish _ _ q18 (fun
          (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q21 :)
        exact Transfer.doneClose _ _ q23); clear n; intro n)
    exact Grid.ints ⟨ℝ⟩ n)

def arch : Grid k :=
  Grid.field k (stdRingHom ℝ).fieldRange 2 (by
    rintro _ ⟨x,rfl⟩
    exact grow_std x)

def residue (s : Scale) : Grid k :=
  Grid.field k s.coefficient s.v (fun _ h => Scale.mod_mem h)

theorem hInt (n : ℤˢ) : G.Mem k discrete (n:ℝˢ) := ⟨n,rfl⟩
theorem hnat (n : ℕˢ) : G.Mem k discrete (n:ℝˢ) :=
  ⟨(n:ℤˢ),hintCast_hnatCast n⟩
theorem standard (x : ℝ) : G.Mem k arch (std x) := ⟨x,rfl⟩
theorem val (s : Scale) (x : s.R) : G.Mem k (residue s) x.val := x.property
theorem up (s : Scale) : ∀ x, G.Mem k arch x → G.Mem k (residue s) x := by
  rintro _ ⟨x,rfl⟩
  exact s.std_mem x

abbrev int : ℤˢ → ℝˢ := hintCast
abbrev nat : ℕˢ → ℝˢ := hnatCast
abbrev embed : ℝ → ℝˢ := std

end
end




end XRTrop






end OAI.NumberTheory.RankCircuits.NSA
