-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Jets.OnPort
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff
import OAI.NumberTheory.ShaFiniteness.Op.Division

/- Modified from ShaFiniteness.Activation.Filler; see also credits in ShaFiniteness. -/

/-!
# Padding trivial paths
-/

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Op

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
  {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
  {J : ArchKitV D.arena} {S : SwitchV D.arena M} {X : D.script.R}

lemma OnPort.triV (h : OnPort W.pool X) : TriV W X := by
  obtain ⟨_,rfl⟩ := h
  intro x y g k
  exact (congrArg _ (diag_inflate W.orth.symm k)).le

lemma TriV.one : TriV W 1 := OnPort.one.triV

private lemma diagV {x y : D.S} {g} (h : (1 : D.script.R).coeff x y g ≠ 0) : x = y := by
  rw [coeff_one] at h
  split at h
  · exact (‹_ ∧ _›).1
  · contradiction

lemma TotalV.one : TotalV W 1 := by
  intro x y g k
  rw [diagV k]

lemma OverflowV.zero : OverflowV W 0 := by
  intro x y g k
  exact (k (coeff_zero ..)).elim

lemma StepV.refl : StepV W J l S X X := by
  right
  exact ⟨1,.one,pure_one,rat_one,.one,.one,by simpa using OverflowV.zero⟩

lemma CloseV.refl (h : Eligible D.n l.safe X) (t : TriV W X) :
    CloseV W J l S X X :=
  ⟨h, fun _ => X, rfl,rfl, fun _ => ⟨h,t⟩, fun _ _ => .refl⟩

lemma TranslateV.one {v : FinEmb D.K D.arena.p} : TranslateV W v 1 := by
  have k := (show (1 : D.script.R).Good D.n from good_one).local v
  refine ⟨⟨.one,pure_one,rat_one,isUnit_one⟩, by simp, ⟨k,by simpa using k⟩,
    1,k,pure_one, by simp, ?_⟩
  intro x y g e
  rw [diagV e]
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Port capture_1 (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (y : capture_1), (capture_2.get y).val ≤ (capture_2.get y).val + ⌈Nat.cast
     (nat_lit 20) * s * Nat.cast capture⌉₊ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := D.S
      let q11 := ParamV.k u q4 s
      let q14 := ProbeV u q4 s
      let q20 := HP q7 q14
      let q21 := WorkshopV.probe W
      let q25 := ieval (hpGet q21) y
      let q38 := hval q25
      let q40 := band q4 s
      let q41 : (Hy ℝ) := hnatCast q4
      let q42 := 20 * std s * q41
      have q43 := @instMulHy._proof_1 ℝ Real.instMul (20 * std s) q41
      have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q61 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * (s * ParamV.L u ^ 2))) :) q8 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q60 := (fun (q17 : Reidx q1) (q18 : ((i : ShelfModel.Sample) → Port (q5 (q17.run i)) (Fin (upDy
        (Nat.cast (q2 (q17.run i)) * (s * ParamV.L u ^ 2)))) :)) (q19 : Rep q17.stage q21 q18) => have q58 := (fun (q22 : Reidx q17.stage) (q23 : (i : ShelfModel.Sample) → q5 (q17.run (q22.run i))) (q24 : Rep q22.stage y q23) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q17) q22) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 (q17.run (q22.run i))) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q17.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx
        (Rep.reidx q6 q17) q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast (q2 (q17.run (q22.run i))) * (s * ParamV.L u ^ 2))) :) q29
        (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q22.run i)) q30 (Rep.reidx q19 q22) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q7 q14 q21) _ q31 :); have q33 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q7 q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q14) (hpGet q21) ((fun i => ⟨⟨PUnit.unit, q5 (q17.run (q22.run i))⟩, Fin (upDy (Nat.cast (q2 (q17.run
        (q22.run i))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q18 (q22.run i)).get) q30 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q7 _ y _ q23 q33 q24 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q14 (hpGet q21) y) _ q34 :); have q36 := (@Transfer.Prog.models_push q22.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q11)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) q25 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q17.run (q22.run i))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i =>
        (q18 (q22.run i)).get (q23 i)) q28 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 q25) _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q38 _ (fun i => ((q18 (q22.run i)).get
        (q23 i)).val) (@Transfer.Prog.models_empty q22.stage) q37 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 20 (std s)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ s)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (20 * std s) _ (fun i => Nat.cast 20 * s)
        (@Transfer.Prog.models_empty q22.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q26 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q41 _ (fun i =>
        Nat.cast (q2 (q17.run (q22.run i)))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q42 _ (fun i => Nat.cast 20 * s * Nat.cast (q2 (q17.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q47) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q42) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i =>
        ⌈Nat.cast 20 * s * Nat.cast (q2 (q17.run (q22.run i)))⌉₊) q39 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q38 q40) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (q38 + q40) _ (fun i => ((q18 (q22.run i)).get (q23 i)).val + ⌈Nat.cast 20 * s * Nat.cast (q2 (q17.run (q22.run i)))⌉₊) q39 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :);
        have q56 := (fun (q54 : ShelfModel.Sample) => q0 (q2 (q17.run (q22.run q54))) (q5 (q17.run (q22.run q54))) (q18 (q22.run q54)) (q23 q54) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q53 q56) :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q17) q58 :) :); (Transfer.discharge _ _ q20 _ _ q16 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q61 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :)
      exact Transfer.doneClose _ _ q65); clear y e; intro capture capture capture y)
  exact Nat.le_add_right ..

end OAI.NumberTheory.ShaFiniteness.Jets
