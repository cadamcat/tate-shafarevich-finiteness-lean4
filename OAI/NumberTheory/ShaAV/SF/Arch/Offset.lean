-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Arch.Offset

/- Modified from ShaFiniteness.Arch.Offset; see also credits in ShaFiniteness. -/

/-!
# Offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR ParamV

variable [FlagTheory.{1}]

namespace Jets

variable {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : Square D.script} (W : WorkshopV D s)

lemma WorkshopV.dist_offset (t : Tape S) [t.Register] (m n : ℕ) [NeZero m] [NeZero n] :
    dist (W.offset t m) (W.offset t n) ≤ r0 / m + r0 / n := by
  have hm : 0 ≤ r0 / m := by unfold r0 C0; positivity
  have hn : 0 ≤ r0 / n := by unfold r0 C0; positivity
  apply t.dist_offset_le (add_nonneg hm hn)
  unfold WorkshopV.label
  generalize W.probe = p
  (suffices q0 : ∀ (capture : Type), ∀ (x17 : ℕ), ∀ (x18 : Port capture (Fin (upDy (Nat.cast x17 * (s * L u ^ 2))))), ∀ (x : capture), @LE.le ℝ _ (|tilt m ((bucketStd m (upDy (Nat.cast x17 * (s * L u ^ 2))) ∘ x18.get) x) - tilt n
     ((bucketStd n (upDy (Nat.cast x17 * (s * L u ^ 2))) ∘ x18.get) x)|) (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Real.instAddMonoid.toAddZeroClass.toAdd) (r0 / Nat.cast m) (r0 / Nat.cast n)) from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.S
      let q7 := D.n
      let q11 := k u q7 s
      let q20 := (ActDataV.script D).S
      let q25 := HFin q11
      let q26 := bucket m q11
      have q27 := @icomp._proof_1 q4 q25 (fixed (Fin m)) q26 (hpGet p)
      let q38 := Arr q4 q25
      let q42 := bucket n q11
      have q43 := @icomp._proof_1 q4 q25 (fixed (Fin n)) q42 (hpGet p)
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q58 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q7 (s * L u ^ 2 :)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q5 i) * (s * L u ^ 2)) :)
        (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProbeV u q7 s) _ (fun i => Fin
        (upDy (Nat.cast (q5 i) * (s * L u ^ 2))) :) q8 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q14 :); have q56 := (fun (q16 : Reidx q1) (q17 : ((i : ShelfModel.Sample) → Port (q2 (q16.run i)) (Fin
        (upDy (Nat.cast (q5 (q16.run i)) * (s * L u ^ 2)))) :)) (q18 : Rep q16.stage p q17) => have q50 := (fun (q19 : El q20) (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → q2 (q16.run (q21.run i)))
        (q23 : Rep q21.stage q19 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((ActDataV.script D).S) _ (fun i => q2 (q16.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx
        (Rep.reidx q3 q16) q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q16.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q16) q21) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q5 (q16.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q6 q16) q21) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q7 (s * L u ^ 2 :)) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2)) :)
        (@Transfer.Prog.models_empty q21.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q25 _ (fun i => Fin (upDy
        (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2))) :) q28 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin m)) _ (fun i => Fin m) q33 (@Transfer.tr_std q21.stage Type
        (Fin m)) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qi1 q11) _ q31 :); have q36 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q25
        (fixed (Fin m))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q25) (fixed (Fin m))) q26 ((fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q21.run i))⟩, Fin (upDy (Nat.cast (q5 (q16.run
        (q21.run i))) * (s * L u ^ 2)))⟩, Fin m⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i => bucketStd m (upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2))) :) q34 q35 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q4 q25 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q33 (@Rep.reidx _ _ _ p q17 q18 q21)) :); have q39 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q38 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q25 (fixed (Fin m)))
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q4) q25) (fixed (Fin m))) q26) (hpGet p) ((fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q21.run i))⟩, Fin (upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2)))⟩, Fin m⟩, bucketStd m
        (upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q17 (q21.run i)).get) q36 q37 :);
        have q40 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin m) (Arr q20 (fixed (Fin m))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) (icomp q26
        (hpGet p)) (fun i => ⟨PUnit.unit, q2 (q16.run (q21.run i))⟩) (fun i => bucketStd m (upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2))) ∘ (q17 (q21.run i)).get :) q24 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q39) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q20 _ q19 _ q22 q40 q23 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qi2 q11) _ q31 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed (Fin n)) _ (fun i => Fin n) q33 (@Transfer.tr_std q21.stage Type (Fin n)) :); have q46 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q25 (fixed (Fin n))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q25) (fixed (Fin n))) q42 ((fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q21.run i))⟩, Fin (upDy (Nat.cast (q5 (q16.run
        (q21.run i))) * (s * L u ^ 2)))⟩, Fin n⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i => bucketStd n (upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2))) :) q45 q44 :);
        have q47 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) q38 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr q25 (fixed (Fin n))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) q25) (fixed (Fin n))) q42) (hpGet p) ((fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q21.run i))⟩, Fin (upDy (Nat.cast
        (q5 (q16.run (q21.run i))) * (s * L u ^ 2)))⟩, Fin n⟩, bucketStd n (upDy (Nat.cast (q5 (q16.run (q21.run i))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :)
        (fun i => (q17 (q21.run i)).get) q46 q37 :); have q48 := (@Transfer.Prog.models_push q21.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin m)) × ρ.1.2) (fun ρ => ρ.1.1.2 → Fin n) (Arr q20 (fixed (Fin n))) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin m)) (fun ρ => ρ.1.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin m) (Arr q20 (fixed (Fin m))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q20) (icomp q26 (hpGet p))) q19) (icomp q42 (hpGet p)) ((fun i => ⟨⟨⟨PUnit.unit, q2 (q16.run (q21.run i))⟩, bucketStd m (upDy (Nat.cast (q5 (q16.run
        (q21.run i))) * (s * L u ^ 2))) ∘ (q17 (q21.run i)).get⟩, q22 i⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin m)) × ρ.1.2)) :) (fun i => bucketStd n (upDy (Nat.cast (q5 (q16.run
        (q21.run i))) * (s * L u ^ 2))) ∘ (q17 (q21.run i)).get :) q41 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q47) :); (Transfer.Prog.tr_readProp _ (fun ρ => |tilt m (ρ.1.1.2 ρ.1.2) - tilt n
        (ρ.2 ρ.1.2)| ≤ r0 / Nat.cast m + r0 / Nat.cast n) _ _ q48 :) :); have q51 := (@Transfer.tr_all q16.stage q20 (fun i => q2 (q16.run i)) (fun x => Transfer.Prog.readProp
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin m)) × ρ.1.2) × (ρ.1.1.2 → Fin n)) (fun ρ => |tilt m (ρ.1.1.2 ρ.1.2) - tilt n (ρ.2 ρ.1.2)| ≤ r0 / Nat.cast m + r0 / Nat.cast n) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin m)) × ρ.1.2) (fun ρ => ρ.1.1.2 → Fin n) (Arr q20 (fixed (Fin n))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin m)) (fun ρ => ρ.1.2) q20 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin m) (Arr q20 (fixed (Fin m))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) (icomp q26 (hpGet p))) x) (icomp q42 (hpGet p)))) (fun i x =>
        |tilt m ((bucketStd m (upDy (Nat.cast (q5 (q16.run i)) * (s * L u ^ 2))) ∘ (q17 i).get) x) - tilt n ((bucketStd n (upDy (Nat.cast (q5 (q16.run i)) * (s * L u ^ 2))) ∘ (q17 i).get) x)| ≤ r0 / Nat.cast m + r0 / Nat.cast n :)
        (Rep.reidx q3 q16) q50 :); have q54 := (fun (q52 : ShelfModel.Sample) => q0 (q2 (q16.run q52)) (q5 (q16.run q52)) (q17 q52) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q51 q54) :) :); (Transfer.discharge _ _ (HP q4
        (ProbeV u q7 s)) _ _ q15 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
      exact Transfer.doneClose _ _ q62); clear p; intro capture capture p)
  intro x
  simp only [Function.comp_apply]
  exact abs_le.mpr (by constructor <;>
    linarith [bucketStd_tilt_bounds m (p.get x), bucketStd_tilt_bounds n (p.get x)])

variable {W} {f : D.script.R}

omit [FlagTheory.{1}] in
lemma TriV.tilt (h : TriV W f) (n : ℕ) [NeZero n] {x y g} (hf : f.coeff x y g ≠ 0) :
    let b := W.label n
    (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin n)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ShaFiniteness.tilt n ((delta% (delta% (delta% ρ.1).1).2)
       (delta% (delta% ρ.1).2)) ≤ ShaFiniteness.tilt n ((delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin n)) × (delta% (delta% ρ.1).2)) (fun ρ =>
      (delta% (delta% (delta% ρ.1).1).2)) (ActDataV.script D).S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → Fin n)) (fun ρ => (delta% (delta% ρ.1).2)) (ActDataV.script D).S (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → Fin n) (Arr D.S (fixed (Fin n))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.toSpectator.1))
      (WorkshopV.label W n)) y) x)) := by
  have hp := h x y g hf
  unfold WorkshopV.label
  generalize W.probe = p at hp ⊢
  dsimp only
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (p : Port capture_1 (Fin (upDy (Nat.cast capture * (s * L u ^ 2))))) {x y : capture_1}, (p.get x).val ≤ (p.get y).val → ShaFiniteness.tilt n ((bucketStd n (upDy
     (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) y) ≤ ShaFiniteness.tilt n ((bucketStd n (upDy (Nat.cast capture * (s * L u ^ 2))) ∘ p.get) x) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := D.S
      let q11 := k u q4 s
      let q14 := ProbeV u q4 s
      let q20 := HP q7 q14
      let q37 := HFin q11
      let q49 := bucket n q11
      have q50 := @icomp._proof_1 q7 q37 (fixed (Fin n)) q49 (hpGet p)
      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 i) * (s * L u ^ 2)) :)
        (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q75 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) => have q8 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * (s * L u ^ 2))) :) q8 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q74 := (fun (q17 : Reidx q1) (q18 : ((i : ShelfModel.Sample) → Port (q5 (q17.run i)) (Fin (upDy (Nat.cast
        (q2 (q17.run i)) * (s * L u ^ 2)))) :)) (q19 : Rep q17.stage p q18) => have q72 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q5 (q17.run (q21.run i))) (q23 : Rep q21.stage x q22) => have q70 := (fun
        (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → q5 (q17.run (q21.run (q24.run i)))) (q26 : Rep q24.stage y q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q17.run (q21.run
        (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q21) q24) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 (q17.run (q21.run (q24.run i)))) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q24.stage) q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q17.run (q21.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q21) q24) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (upDy (Nat.cast (q2 (q17.run (q21.run (q24.run i)))) * (s * L u ^ 2))) :) q30 (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q20 _ p _ (fun i => q18 (q21.run (q24.run i))) q31 (Rep.reidx (@Rep.reidx _ q20 _ p q18 q19 q21) q24) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q7 q14 p) _ q32 :); have q34 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q7 q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q14) (hpGet p) ((fun i => ⟨⟨PUnit.unit, q5 (q17.run (q21.run (q24.run i)))⟩, Fin (upDy (Nat.cast (q2 (q17.run
        (q21.run (q24.run i)))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q18 (q21.run (q24.run i))).get) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ x _
        (fun i => q22 (q24.run i)) q34 (Rep.reidx q23 q24) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q14 (hpGet p) x) _ q35 :); have q38 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × ℕ) (fun ρ =>
        Fin ρ.2) q37 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (ieval (hpGet p) x) ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q17.run (q21.run
        (q24.run i)))) * (s * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q18 (q21.run (q24.run i))).get (q22 (q24.run i))) q29 q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 (ieval
        (hpGet p) x)) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval (hpGet p) x)) _ (fun i => ((q18 (q21.run (q24.run i))).get (q22 (q24.run i))).val)
        (@Transfer.Prog.models_empty q24.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ y _ q25 q34 q26 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q14 (hpGet p) y) _ q41 :);
        have q43 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q37 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (ieval (hpGet p) y) ((fun i => ⟨PUnit.unit, upDy (Nat.cast
        (q2 (q17.run (q21.run (q24.run i)))) * (s * L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q18 (q21.run (q24.run i))).get (q25 i)) q29 q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11
        (ieval (hpGet p) y)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval (hpGet p) y)) _ (fun i => ((q18 (q21.run (q24.run i))).get (q25 i)).val) q40 q44 :);
        have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :); have q69 := (fun (q47 : Reidx q24.stage) (q48 : ∀ (i : ShelfModel.Sample), ((q18 (q21.run (q24.run (q47.run i)))).get (q22 (q24.run
        (q47.run i)))).val ≤ ((q18 (q21.run (q24.run (q47.run i)))).get (q25 (q47.run i))).val) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 (q17.run (q21.run (q24.run
        (q47.run i))))) * (s * L u ^ 2)) :) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
        (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q21) q24) q47))) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q17) q21) q24) q47 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q17.run (q21.run (q24.run (q47.run i)))))
        (@Transfer.Prog.models_empty q47.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i => Fin (upDy (Nat.cast (q2 (q17.run (q21.run (q24.run
        (q47.run i))))) * (s * L u ^ 2))) :) q54 q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin n)) _ (fun i => Fin n) q55 (@Transfer.tr_std q47.stage Type (Fin n)) :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qi1 q11) _ q51 :); have q58 := (@Transfer.Prog.models_push q47.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q37 (fixed
        (Fin n))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q37) (fixed (Fin n))) q49 ((fun i => ⟨⟨⟨PUnit.unit, q5 (q17.run (q21.run (q24.run (q47.run i))))⟩, Fin (upDy (Nat.cast (q2 (q17.run
        (q21.run (q24.run (q47.run i))))) * (s * L u ^ 2)))⟩, Fin n⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i => bucketStd n (upDy (Nat.cast (q2 (q17.run (q21.run (q24.run
        (q47.run i))))) * (s * L u ^ 2))) :) q56 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q7 q37 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q55 (@Rep.reidx _ q20 _ p _ (Rep.reidx
        (@Rep.reidx _ q20 _ p q18 q19 q21) q24) q47)) :); have q60 := (@Transfer.Prog.models_push q47.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q7 q37)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q37 (fixed (Fin n))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q37) (fixed (Fin n))) q49) (hpGet p) ((fun i =>
        ⟨⟨⟨⟨PUnit.unit, q5 (q17.run (q21.run (q24.run (q47.run i))))⟩, Fin (upDy (Nat.cast (q2 (q17.run (q21.run (q24.run (q47.run i))))) * (s * L u ^ 2)))⟩, Fin n⟩, bucketStd n (upDy (Nat.cast (q2 (q17.run (q21.run (q24.run
        (q47.run i))))) * (s * L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i => (q18 (q21.run (q24.run (q47.run i)))).get) q58 q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q5 (q17.run (q21.run (q24.run (q47.run i))))) (@Transfer.Prog.models_empty q47.stage) q53 :);
        have q62 := (@Transfer.Prog.models_push q47.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin n) (Arr q7 (fixed (Fin n))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) (icomp q49
        (hpGet p)) (fun i => ⟨PUnit.unit, q5 (q17.run (q21.run (q24.run (q47.run i))))⟩) (fun i => bucketStd n (upDy (Nat.cast (q2 (q17.run (q21.run (q24.run (q47.run i))))) * (s * L u ^ 2))) ∘ (q18 (q21.run (q24.run
        (q47.run i)))).get :) q61 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q60) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q7 _ y _ (fun i => q25 (q47.run i)) q62 (Rep.reidx q26 q47) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ x _ (fun i => q22 (q24.run (q47.run i))) q63 (Rep.reidx (Rep.reidx q23 q24) q47) :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ShaFiniteness.tilt n
        (ρ.1.1.2 ρ.1.2) ≤ ShaFiniteness.tilt n (ρ.1.1.2 ρ.2)) _ _ q64 :); have q67 := (fun (q66 : ShelfModel.Sample) => q0 _ _ _ (q48 q66) :); (Transfer.doneBase q47.stage _ (Transfer.finish _ _ q65 q67) :) :);
        (Transfer.dischargeProof _ _ _ hp _ q46 q69 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q17) q21) q70 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q17) q72 :) :);
        (Transfer.discharge _ _ q20 _ _ q16 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
      exact Transfer.doneClose _ _ q79); clear x y hf p hp; intro capture capture p x y hp)
  exact tilt_strictAnti.antitone (bucketStd_mono hp)

lemma TriV.offset (h : TriV W f) (hf : f.Rat D.n) (t : Tape S) [t.Register]
    (n : ℕ) [NeZero n] :
    warp (t.act f) (W.offset t n) = W.offset t n :=
  warp_eq (t.specAction.stable_flag hf fun _ _ _ => h.tilt n)

end Jets
end OAI.NumberTheory.ShaFiniteness
