-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Pricing

/-!
## Eligibility and cost of forward transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

section
variable {R I : Type*} [Monoid R]

def run (L : List I) (f : I → R) : R := (L.map f).prod

lemma run_congr {L : List I} {f g : I → R} (h : ∀ i ∈ L, f i = g i) :
    run L f = run L g :=
  congrArg List.prod (List.map_congr_left h)

@[simp] lemma run_nil (f : I → R) : run [] f = 1 := by simp [run]

@[simp] lemma run_cons (i : I) (L : List I) (f : I → R) :
    run (i :: L) f = f i * run L f := by simp [run]

@[simp] lemma run_append (L L' : List I) (f : I → R) :
    run (L ++ L') f = run L f * run L' f := by simp [run]

lemma run_closed {p : R → Prop} {L : List I} {f : I → R}
    (h : p 1) (hm : ∀ {x y}, p x → p y → p (x*y))
    (hf : ∀ i, p (f i)) : p (run L f) := by
  induction L with
  | nil => simpa
  | cons i L ih => simpa using hm (hf i) ih

lemma run_one (L : List I) : run L (fun _ => (1:R)) = 1 := by simp [run]

lemma run_commute {L : List I} {f : I → R} {x : R}
    (h : ∀ i ∈ L, Commute x (f i)) : Commute x (run L f) := by
  apply Commute.list_prod_right
  simpa

lemma run_mul {L : List I} (hne : L.Nodup) (f g : I → R)
    (h : ∀ i j, i ≠ j → Commute (g i) (f j)) :
    run L (fun i => f i * g i) = run L f * run L g := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hne
    rw [run_cons, run_cons, run_cons, ih hne.2]
    exact (run_commute (fun j hj => h i j (by rintro rfl; exact hne.1 hj))).mul_mul_mul_comm _ _

end

lemma inverseR {R : Type*} [MonoidWithZero R] {x y : R} (h : Commute x y) :
    Commute x (Ring.inverse y) := by
  by_cases hy : IsUnit y
  · obtain ⟨_,rfl⟩ := hy
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  rw [Ring.inverse_non_unit _ hy]; simp

lemma inverseL {R : Type*} [MonoidWithZero R] {x y : R} (h : Commute x y) :
    Commute (Ring.inverse x) y := (inverseR h.symm).symm

namespace TwoWay

variable {S : Obj.{0}} [HIdx S] {K : Type} [Field K] [NumberField K] {n : ℕˢ}

lemma one : TwoWay n (1 : Op S K Gate) := by simp [TwoWay]

lemma gate (g : Gate) : TwoWay n (Op.gate g : Op S K Gate) := by
  rw [TwoWay, (gate_info g).2]
  exact ⟨(gate_info g).1, Op.rat_gate _, Op.rat_gate _⟩

lemma mul [Fits S n] {X Y : Op S K Gate} (h : TwoWay n X) (h' : TwoWay n Y) :
    TwoWay n (X*Y) :=
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, by
    rw [Ring.inverse_mul (.inl h.1)]
    exact h'.2.2.mul h.2.2⟩

end TwoWay

lemma wheel_nd (u : Param) : (wheel u).Nodup := by
  rw [wheel, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange _).map (by simp [Function.Injective])⟩

lemma wheel_length (u : Param) : (wheel u).length = u.cap+1 := by simp [wheel]

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}

lemma shift_commute (l : Layout u M) (f g) : Commute (l.shift f) (l.shift g) := by
  rw [Commute,SemiconjBy,← l.shift_add,← l.shift_add,add_comm]

namespace Workshop

variable (W : Workshop D s) (l : Layout u M) (S : Switch D.arena M)

lemma bend_bend (i j) : Commute (W.bend l S i) (W.bend l S j) := by
  rw [Commute, SemiconjBy]
  simp only [bend,twist,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  (suffices q0 : ∀ (capture : Type), ∀ (x12 : ℕ), ∀ (x13 : Port capture (Grid (Param.lvl u i) × Fin (upDy (Nat.cast x12 * Param.jScale u s i)))), ∀ (x14 : Port capture (Grid (Param.lvl u j) × Fin (upDy
     (Nat.cast x12 * Param.jScale u s j)))), @Eq (capture → Gate) (fun (x15 : capture) => @HMul.hMul Gate Gate Gate (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) (((fun c => Switch.gates S l i c.1) ∘ x13.get) x15) (((fun c =>
     Switch.gates S l j c.1) ∘ x14.get) x15)) (fun (x15 : capture) => @HMul.hMul Gate Gate Gate (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) (((fun c => Switch.gates S l j c.1) ∘ x14.get) x15) (((fun c =>
     Switch.gates S l i c.1) ∘ x13.get) x15)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q8 := D.n
      let q10 := Param.lvl u i
      let q14 := Param.j u q8 s i
      let q19 := Station u q8 s i
      let q25 := station W i
      let q27 := Param.lvl u j
      let q31 := Param.j u q8 s j
      let q36 := Station u q8 s j
      let q42 := station W j
      let q47 := fixed Gate
      let q53 := Arr q5 q47
      have q54 := @ActData.nf E u D
      have q55 := @ActData.gal E u D
      have q56 := twist._proof_1 q10 q14 (Switch.gates S l i)
      let q57 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid q10 × Fin ρ.2 → Gate) (fun ρ c => Switch.gates S l i c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q14) (Arr (HCoord q10 q14) q47) q56
      let q58 := icomp q57 (hpGet q25)
      have q65 := twist._proof_1 q27 q31 (Switch.gates S l j)
      let q66 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid q27 × Fin ρ.2 → Gate) (fun ρ c => Switch.gates S l j c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q31) (Arr (HCoord q27 q31) q47) q65
      let q67 := icomp q66 (hpGet q42)
      have q78 := fun (q43 : ShelfModel.Stage) => have q76 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q43 q5 q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q44 (@Transfer.Prog.models_empty q43) q45 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q46 (@Transfer.tr_std q43 Type Gate) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q75 := (fun
        (q50 : Reidx q43) (q51 : (i : ShelfModel.Sample) → q44 (q50.run i) → Gate) (q52 : Rep q50.stage q58 q51) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q44 (q50.run i))
        (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q45 q50) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q59 (@Transfer.tr_std q50.stage Type Gate) :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q60 :); have q74 := (fun (q62 : Reidx q50.stage) (q63 : (i : ShelfModel.Sample) → q44 (q50.run (q62.run i)) → Gate) (q64 : Rep q62.stage q67 q63) =>
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q44 (q50.run (q62.run i))) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q45 q50) q62) :); have q69 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Gate) q53 _ q58 _ (fun i => q51 (q62.run i)) q68 (Rep.reidx q52 q62) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q53 _ q67 _ q63 q69 q64 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q47 _ (fun i => Gate) q68 (@Transfer.tr_std q62.stage Type Gate) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q62.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q53
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q53 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q58) q67) q53 (fun i => ⟨⟨⟨PUnit.unit, q44 (q50.run (q62.run i))⟩, q51
        (q62.run i)⟩, q63 i⟩) q70 q72 :); (Transfer.doneBase q62.stage _ q73 :) :); (Transfer.discharge _ _ q53 _ _ q61 q74 :) :); (Transfer.discharge _ _ q53 _ _ q49 q75 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) Type) q76 :)
      have q130 := fun (q105 : ShelfModel.Stage) => have q128 := (fun (q106 : ShelfModel.Sample → Type) (q107 : Rep q105 q5 q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q106
        (@Transfer.Prog.models_empty q105) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q108 (@Transfer.tr_std q105 Type Gate) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q109 :); have q127 := (fun (q111 : Reidx q105) (q112 : (i : ShelfModel.Sample) → q106 (q111.run i) → Gate) (q113 : Rep q111.stage q67 q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _
        (fun i => q106 (q111.run i)) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx q107 q111) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q114 (@Transfer.tr_std q111.stage Type Gate) :);
        have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q115 :); have q126 := (fun (q117 : Reidx q111.stage) (q118 : (i : ShelfModel.Sample) → q106 (q111.run (q117.run i)) → Gate) (q119 : Rep q117.stage q58 q118) =>
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q106 (q111.run (q117.run i))) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q107 q111) q117) :);
        have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q53 _ q67 _ (fun i => q112 (q117.run i)) q120 (Rep.reidx q113 q117) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q53 _ q58 _ q118 q121 q119 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q120 (@Transfer.tr_std q117.stage Type Gate) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :);
        have q125 := (@Transfer.Prog.fits q117.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q53 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q53 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q67) q58) q53
        (fun i => ⟨⟨⟨PUnit.unit, q106 (q111.run (q117.run i))⟩, q112 (q117.run i)⟩, q118 i⟩) q122 q124 :); (Transfer.doneBase q117.stage _ q125 :) :); (Transfer.discharge _ _ q53 _ _ q116 q126 :) :);
        (Transfer.discharge _ _ q53 _ _ q110 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 (Type 1) Type) q128 :)
      have q142 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid q10)) _ (fun i => Grid q10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q10)) :);
        have q140 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q138 := (fun (q6 : ShelfModel.Sample → ℕ)
        (q7 : Rep q1 q8 q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q8
        (Param.jScale u s i)) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q6 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q13 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q14) _ (fun i_1 => Fin (upDy (Nat.cast (q6 i_1) * Param.jScale u s i))) q11 q16 :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i_1 => Grid q10 × Fin (upDy (Nat.cast (q6 i_1) * Param.jScale u s i))) q9 q18 :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q20 :); have q137 := (fun (q22 : Reidx q1) (q23 : (i_1 : ShelfModel.Sample) → Port (q2 (q22.run i_1)) (Grid q10 × Fin (upDy (Nat.cast (q6
        (q22.run i_1)) * Param.jScale u s i)))) (q24 : Rep q22.stage q25 q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid q27)) _ (fun i => Grid q27) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type (Grid q27)) :); have q29 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q6 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q7 q22) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q8 (Param.jScale u s j)) _ q29 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => upDy (Nat.cast (q6 (q22.run i)) * Param.jScale u s j)) (@Transfer.Prog.models_empty q22.stage) q30 :); have q33 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q31) _ (fun i => Fin (upDy (Nat.cast (q6 (q22.run i)) * Param.jScale u s j))) q28 q33 :); have q35 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Grid q27 × Fin (upDy (Nat.cast (q6 (q22.run i)) * Param.jScale u s j))) q26 q35 :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q37 :); have q136 := (fun (q39 : Reidx q22.stage) (q40 : (i : ShelfModel.Sample) → Port (q2 (q22.run (q39.run i))) (Grid q27 × Fin (upDy (Nat.cast (q6 (q22.run
        (q39.run i))) * Param.jScale u s j)))) (q41 : Rep q39.stage q42 q40) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q22.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx
        (Rep.reidx q3 q22) q39) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid q10)) _ (fun i => Grid q10) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type (Grid q10)) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q6 (q22.run (q39.run i_1))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (dyLen._proof_1 q8 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q7 q22) q39))) :); have q82 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q14) _ (fun i_1 => Fin (upDy (Nat.cast (q6 (q22.run (q39.run i_1))) * Param.jScale u s i))) q80 q82 :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i_1 => Grid q10 × Fin (upDy (Nat.cast (q6 (q22.run
        (q39.run i_1))) * Param.jScale u s i))) q79 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q85 (@Transfer.tr_std q39.stage Type Gate) :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q19 q47) _ q57 _ (fun i_1 c => Switch.gates S l i c.1) q86 (@Transfer.Prog.rep_read _ _ _ _ _ _ q56 _ q81) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q19 q25) _
        (@Transfer.Prog.models_push _ _ _ _ _ q25 _ _ q85 (@Rep.reidx _ _ _ q25 q23 q24 q39)) :); have q89 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q19) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q19 q47) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q19) q47) q57) (hpGet q25) (fun i_1 => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run
        (q39.run i_1))⟩, Grid q10 × Fin (upDy (Nat.cast (q6 (q22.run (q39.run i_1))) * Param.jScale u s i))⟩, Gate⟩, fun c => Switch.gates S l i c.1⟩) (fun i_1 => (q23 (q39.run i_1)).get) q87 q88 :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q5 q19 q47 q57 (hpGet q25)) _ q89 :); have q91 := (@Transfer.Prog.models_push ((q39.stage : ShelfModel.Stage) :) ((_ : PUnit.{1}) × Type) (((fun ρ =>
        ρ.2 → Gate) : ((_ : PUnit.{1}) × Type → Type)) :) ((q53 : Obj) :) (((Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) : (Transfer.Prog.Env ((_ : PUnit.{1}) × Type))) :) ((q58 : (Obj.El q53)) :) (((fun i =>
        ⟨PUnit.unit, q2 (q22.run (q39.run i))⟩) : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (((fun i_1 => (fun c => Switch.gates S l i c.1) ∘ (q23 (q39.run i_1)).get) : ((i : ShelfModel.Sample) → q2 (q22.run
        (q39.run i)) → Gate)) :) q79 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid q27)) _ (fun i => Grid q27) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type (Grid q27)) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => upDy (Nat.cast (q6 (q22.run (q39.run i))) * Param.jScale u s j)) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (dyLen._proof_1 q8 (Param.jScale u s j)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q7 q22) q39))) :); have q94 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q31) _ (fun i => Fin (upDy (Nat.cast (q6 (q22.run (q39.run i))) * Param.jScale u s j))) q92 q94 :);
        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => Grid q27 × Fin (upDy (Nat.cast (q6 (q22.run
        (q39.run i))) * Param.jScale u s j))) q79 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q47 _ (fun i => Gate) q97 (@Transfer.tr_std q39.stage Type Gate) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q36 q47) _ q66 _ (fun i c => Switch.gates S l j c.1) q98 (@Transfer.Prog.rep_read _ _ _ _ _ _ q65 _ q93) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q5 q36 q42) _
        (@Transfer.Prog.models_push _ _ _ _ _ q42 _ q40 q97 q41) :); have q101 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q36)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q36 q47) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q36) q47) q66) (hpGet q42) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run (q39.run i))⟩, Grid q27 × Fin (upDy (Nat.cast (q6 (q22.run
        (q39.run i))) * Param.jScale u s j))⟩, Gate⟩, fun c => Switch.gates S l j c.1⟩) (fun i => (q40 i).get) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q5 q36 q47 q66 (hpGet q42)) _ q101 :);
        have q103 := (@Transfer.Prog.models_push ((q39.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (((fun ρ => ρ.1.2 → Gate) : ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate) → Type)) :) ((q53 : Obj) :)
        (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q53 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q58) : (Transfer.Prog.Env ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)))) :)
        ((q67 : (Obj.El q53)) :) (((fun i_1 => ⟨⟨PUnit.unit, q2 (q22.run (q39.run i_1))⟩, (fun c => Switch.gates S l i c.1) ∘ (q23 (q39.run i_1)).get⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate))) :) (((fun i =>
        (fun c => Switch.gates S l j c.1) ∘ (q40 i).get) : ((i : ShelfModel.Sample) → q2 (q22.run (q39.run i)) → Gate)) :) q91 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q103 :);
        have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q130) _ (@Transfer.Prog.models_push _ _ _ q53 _ q58 _ _ (@Transfer.Prog.models_push _ _ _ q53 _ q67 _ _ q79 q102) q90) :); have q134 := (fun
        (q132 : ShelfModel.Sample) => q0 (q2 (q22.run (q39.run q132))) (q6 (q22.run (q39.run q132))) (q23 (q39.run q132)) (q40 q132) :); have q135 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q104 q131) q134 :);
        (Transfer.doneBase q39.stage _ q135 :) :); (Transfer.discharge _ _ (HP q5 q36) _ _ q38 q136 :) :); (Transfer.discharge _ _ (HP q5 q19) _ _ q21 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q138 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q140 :)
      exact Transfer.doneClose _ _ q142); intro capture capture capture capture)
  funext
  simp only [Function.comp_apply, Switch.gates,gates]
  exact (shift_commute l _ _).eq

lemma shift_bend (i) (f : M → u.Γ) : Commute (Op.gate (l.shift f)) (W.bend l S i) := by
  rw [Commute, SemiconjBy, ← Op.control_const]
  simp only [bend,twist,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  (suffices q0 : ∀ (capture : Type), ∀ (x12 : ℕ), ∀ (x13 : Port capture (Grid (Param.lvl u i) × Fin (upDy (Nat.cast x12 * Param.jScale u s i)))), @Eq (capture → Gate) (fun (x14 : capture) => @HMul.hMul Gate Gate Gate
     (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) ((fun x => Layout.shift l f) x14) (((fun c => Switch.gates S l i c.1) ∘ x13.get) x14)) (fun (x14 : capture) => @HMul.hMul Gate Gate Gate
     (@instHMul Gate Gate.instGroup.toMulOneClass.toMul) (((fun c => Switch.gates S l i c.1) ∘ x13.get) x14) ((fun x => Layout.shift l f) x14)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := D.S
      let q8 := D.n
      let q10 := Param.lvl u i
      let q14 := Param.j u q8 s i
      let q19 := Station u q8 s i
      let q25 := station W i
      let q30 := fixed Gate
      let q36 := Arr q5 q30
      let q40 := (ActData.script D).S
      have q47 := fun (q37 : ShelfModel.Stage) => have q45 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q37 q40 q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ q38 (@Transfer.Prog.models_empty q37) q39 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q41 (@Transfer.tr_std q37 Type Gate) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :);
        have q44 := (@Transfer.Prog.fits q37 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => Layout.shift l f) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q40) (Arr q40 q30) (fun i =>
        ⟨PUnit.unit, q38 i⟩) q41 q43 :); (Transfer.doneBase q37 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 1) Type) q45 :)
      have q48 := Transfer.doneClose _ _ q47
      let q49 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => Layout.shift l f) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q36 q48
      have q56 := @ActData.nf E u D
      have q57 := @ActData.gal E u D
      have q58 := twist._proof_1 q10 q14 (Switch.gates S l i)
      let q59 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid q10 × Fin ρ.2 → Gate) (fun ρ c => Switch.gates S l i c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q14) (Arr (HCoord q10 q14) q30) q58
      let q60 := icomp q59 (hpGet q25)
      have q71 := fun (q26 : ShelfModel.Stage) => have q69 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q26 q5 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q27 (@Transfer.Prog.models_empty q26) q28 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q29 (@Transfer.tr_std q26 Type Gate) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q68 := (fun
        (q33 : Reidx q26) (q34 : (i : ShelfModel.Sample) → q27 (q33.run i) → Gate) (q35 : Rep q33.stage q49 q34) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q27 (q33.run i))
        (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q28 q33) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q50 (@Transfer.tr_std q33.stage Type Gate) :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q67 := (fun (q53 : Reidx q33.stage) (q54 : (i : ShelfModel.Sample) → q27 (q33.run (q53.run i)) → Gate) (q55 : Rep q53.stage q60 q54) =>
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q27 (q33.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q28 q33) q53) :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Gate) q36 _ q49 _ (fun i => q34 (q53.run i)) q61 (Rep.reidx q35 q53) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q36 _ q60 _ q54 q62 q55 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q30 _ (fun i => Gate) q61 (@Transfer.tr_std q53.stage Type Gate) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (@Transfer.Prog.fits q53.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q36
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q49) q60) q36 (fun i => ⟨⟨⟨PUnit.unit, q27 (q33.run (q53.run i))⟩, q34
        (q53.run i)⟩, q54 i⟩) q63 q65 :); (Transfer.doneBase q53.stage _ q66 :) :); (Transfer.discharge _ _ q36 _ _ q52 q67 :) :); (Transfer.discharge _ _ q36 _ _ q32 q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type 1) Type) q69 :)
      have q112 := fun (q87 : ShelfModel.Stage) => have q110 := (fun (q88 : ShelfModel.Sample → Type) (q89 : Rep q87 q5 q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q88 (@Transfer.Prog.models_empty q87) q89 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q90 (@Transfer.tr_std q87 Type Gate) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q109 := (fun
        (q93 : Reidx q87) (q94 : (i : ShelfModel.Sample) → q88 (q93.run i) → Gate) (q95 : Rep q93.stage q60 q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q88 (q93.run i))
        (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q89 q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q96 (@Transfer.tr_std q93.stage Type Gate) :);
        have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q108 := (fun (q99 : Reidx q93.stage) (q100 : (i : ShelfModel.Sample) → q88 (q93.run (q99.run i)) → Gate) (q101 : Rep q99.stage q49 q100) =>
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q88 (q93.run (q99.run i))) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx (Rep.reidx q89 q93) q99) :); have q103 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Gate) q36 _ q60 _ (fun i => q94 (q99.run i)) q102 (Rep.reidx q95 q99) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q36 _ q49 _ q100 q103 q101 :); have q105 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q102 (@Transfer.tr_std q99.stage Type Gate) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q107 := (@Transfer.Prog.fits q99.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q36
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q60) q49) q36 (fun i => ⟨⟨⟨PUnit.unit, q88 (q93.run (q99.run i))⟩, q94
        (q99.run i)⟩, q100 i⟩) q104 q106 :); (Transfer.doneBase q99.stage _ q107 :) :); (Transfer.discharge _ _ q36 _ _ q98 q108 :) :); (Transfer.discharge _ _ q36 _ _ q92 q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q110 :)
      have q123 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed (Grid q10)) _ (fun i => Grid q10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q10)) :);
        have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q119 := (fun (q6 : ShelfModel.Sample → ℕ)
        (q7 : Rep q1 q8 q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q8
        (Param.jScale u s i)) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q6 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q13 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q14) _ (fun i_1 => Fin (upDy (Nat.cast (q6 i_1) * Param.jScale u s i))) q11 q16 :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i_1 => Grid q10 × Fin (upDy (Nat.cast (q6 i_1) * Param.jScale u s i))) q9 q18 :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q20 :); have q118 := (fun (q22 : Reidx q1) (q23 : (i_1 : ShelfModel.Sample) → Port (q2 (q22.run i_1)) (Grid q10 × Fin (upDy (Nat.cast (q6
        (q22.run i_1)) * Param.jScale u s i)))) (q24 : Rep q22.stage q25 q23) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gate) q36 _ q49 _ (fun i x => Layout.shift l f) q72 (@Transfer.Prog.rep_read _ _ _ _ _ q36 q48 _ q72) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed
        (Grid q10)) _ (fun i => Grid q10) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage Type (Grid q10)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q6
        (q22.run i_1)) * Param.jScale u s i)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q8 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _
        (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx q1 _ _ _ q6 q7 q22))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin q14) _
        (fun i_1 => Fin (upDy (Nat.cast (q6 (q22.run i_1)) * Param.jScale u s i))) q74 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _
        (fun i_1 => Grid q10 × Fin (upDy (Nat.cast (q6 (q22.run i_1)) * Param.jScale u s i))) q72 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Gate) q79 (@Transfer.tr_std q22.stage Type Gate) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q19 q30) _ q59 _ (fun i_1 c => Switch.gates S l i c.1) q80 (@Transfer.Prog.rep_read _ _ _ _ _ _ q58 _ q75) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q5 q19 q25) _ (@Transfer.Prog.models_push _ _ _ _ _ q25 _ q23 q79 q24) :); have q83 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2) (Arr q5 q19) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q19 q30) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q19) q30) q59) (hpGet q25) (fun i_1 => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run i_1)⟩, Grid q10 × Fin (upDy
        (Nat.cast (q6 (q22.run i_1)) * Param.jScale u s i))⟩, Gate⟩, fun c => Switch.gates S l i c.1⟩) (fun i_1 => (q23 i_1).get) q81 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q5 q19 q30 q59
        (hpGet q25)) _ q83 :); have q85 := (@Transfer.Prog.models_push ((q22.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (((fun ρ => ρ.1.2 → Gate) : ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate) → Type)) :)
        ((q36 : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5) q49) : (Transfer.Prog.Env
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)))) :) ((q60 : (Obj.El q36)) :) (((fun i => ⟨⟨PUnit.unit, q2 (q22.run i)⟩, fun x => Layout.shift l f⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate))) :) (((fun i_1 =>
        (fun c => Switch.gates S l i c.1) ∘ (q23 i_1).get) : ((i : ShelfModel.Sample) → q2 (q22.run i) → Gate)) :) q73 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q85 :);
        have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _ (@Transfer.Prog.models_push _ _ _ q36 _ q49 _ _ (@Transfer.Prog.models_push _ _ _ q36 _ q60 _ _ q72 q84)
        (@Transfer.Prog.rep_read _ _ _ _ _ q36 q48 _ q72)) :); have q116 := (fun (q114 : ShelfModel.Sample) => q0 (q2 (q22.run q114)) (q6 (q22.run q114)) (q23 q114) :); have q117 := (Transfer.finish _ _
        (Transfer.tr_eq _ _ _ _ _ _ q86 q113) q116 :); (Transfer.doneBase q22.stage _ q117 :) :); (Transfer.discharge _ _ (HP q5 q19) _ _ q21 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
      exact Transfer.doneClose _ _ q123); intro capture capture capture)
  funext
  simp only [Function.comp_apply, Switch.gates,gates]
  exact (shift_commute l _ _).eq

lemma bend_station (i) : OnPort (W.station i) (W.bend l S i) := ⟨_,rfl⟩

lemma raw_bend {i j} (hne : i ≠ j) (P a) :
    Commute (W.raw S i P a) (W.bend l S j) :=
  (W.raw_on ..).commute (W.raw_pure ..) (W.bend_station ..) (W.orth_both hne.symm).symm

lemma bend_term {i j} (hne : i ≠ j) (P a) :
    Commute (W.bend l S i) (W.term l S j P a) :=
  let h := W.bend_bend l S i j
  ((inverseR h).mul_right (W.raw_bend l S hne.symm P a).symm).mul_right h

/-- We only need commutation with a term that hasn't begun its path. -/
lemma center_term {i j} (hne : i ≠ j) {P} (hp : (S.fixture i).Site P) (Q a) :
    Commute (W.term l S i P none) (W.term l S j Q a) :=
  let h := W.bend_term l S hne Q a
  let k := W.raw_bend l S hne P none
  let g := (W.raw_station S i hp).commute (W.raw_pure ..) (W.raw_on S j Q a) (W.orth_both hne)
  ((inverseL h).mul_left (((inverseR k).mul_right g).mul_right k)).mul_left h

lemma term_supported (i P a) : (W.term l S i P a).Supported l.safe := by
  have h : (W.bend l S i).Supported l.safe := by
    rw [bend_eq]
    apply Arch.Frame.bend_supported
    intro
    simp only [Switch.gates,gates]
    exact l.mark_shift _
  exact (h.inverse.mul_subgroup ((W.raw_pure ..).supported_subgroup l.safe)).mul_subgroup h

private lemma eligible_of {safe : Subgroup Gate} {X : D.script.R} (hs : X.Supported safe)
    {L R C : D.script.R} (hl : TwoWay D.n L) (hr : TwoWay D.n R)
    (hc : C.Rat D.n) (hp : C.Pure) (hu : IsUnit C) (e : X = L*C*R) :
    Eligible D.n safe X :=
  ⟨e.symm ▸ (hl.1.mul hu).mul hr.1, e.symm ▸ (hl.2.1.mul hc).mul hr.2.1,
    hs,hs.inverse, _,_,_,hl,hr,hc,hp,hu,e⟩

variable {P : u.Index → Pt} (hP : ∀ i, (S.fixture i).Site (P i))
include hP

lemma eligible (σ) (a) : Eligible D.n l.safe (W.ride l S σ P a) := by
  let π := (perm D l σ)⁻¹
  let U := wheel u
  have hπ : π ∈ l.safe := l.mark_inv_perm _
  have hs : (W.ride l S σ P a).Supported l.safe :=
    (run_closed (p := fun x : D.script.R => x.Supported l.safe)
      (Op.pure_one.supported_subgroup l.safe)
      Op.Supported.mul_subgroup
      (fun i => W.term_supported l S i (P i) (a i))).mul_subgroup
      ((Op.supported_gate π).mono (Set.singleton_subset_iff.mpr hπ))
  let left i := Ring.inverse (W.bend l S i)
  let center i := W.raw S i (P i) (a i)
  have hL : TwoWay D.n (run U left) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    unfold left; rw [bend_eq,Arch.Frame.bend_inverse]
    exact Arch.Frame.bend_twoWay ..
  have hR : TwoWay D.n (run U (W.bend l S)) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    rw [bend_eq]
    exact Arch.Frame.bend_twoWay ..
  refine eligible_of hs hL (hR.mul (TwoWay.gate π)) (C := run U center) ?_ ?_ ?_ ?_
  · exact run_closed Op.rat_one Op.Rat.mul (fun i => W.raw_rat S i (hP i) (a i))
  · exact run_closed Op.pure_one Op.Pure.mul (fun i => W.raw_pure ..)
  · exact run_closed isUnit_one IsUnit.mul (fun i => W.raw_unit S i _ (hP i))
  rw [← mul_assoc, ← run_mul (wheel_nd u), ← run_mul (wheel_nd u)]
  · rfl
  · exact fun _ _ h => (inverseR (W.bend_bend ..)).mul_right (W.raw_bend l S h.symm _ _).symm
  · exact fun _ _ h => inverseR (W.raw_bend l S h _ _)

lemma onPool (σ) : OnPort W.pool (W.ride l S σ P (fun _ => none)) := by
  refine OnPort.mul (run_closed OnPort.one OnPort.mul (fun i => ?_)) (OnPort.gate _)
  apply OnPort.larger (q' := Pool.port _ _ _ i)
  rw [term,bend_inv]
  refine (OnPort.mul ⟨_,rfl⟩ (W.raw_station S i (hP i))).mul (W.bend_station ..)

omit hP

lemma idle (hz : S.z = 0) (σ) :
    W.hub l S σ = Op.gate ((perm D l σ)⁻¹) := by
  simp [hub,ride,hz,term_zero]

set_option maxHeartbeats 4000000 in
lemma clears (h : Normal E u) (σ) :
    Clears D.n (s * u.X^39) (W.hub l S σ) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q1 := (ActData.script D).S
   let q2 := D.toSpectator
   have q3 := @ActData.nf E u D
   have q4 := @ActData.gal E u D
   have q5 := @run_cons (Script.R (ActData.script D)) (Param.Index u) Op.instRingOfHIdxOfGroup.toMonoid none (List.map some (List.finRange (Param.cap u))) (fun i => term W l S i (S.z i σ) none)
   let q6 := q2.n
   have q7 := @congrArg _ Prop _ _ (fun _a => Clears q6 (s * Param.X u ^ 39) (_a * Op.gate (perm D l σ)⁻¹)) q5
   have q8 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q9 := @CharP.cast_eq_zero _ _ _ (@CharP.ofCharZero _ _ q8)
   let q10 : ℝ := Nat.cast (Param.cap u)
   let q11 := s / q10
   have q12 := congrFun' (@congrArg _ (ℝ → ℝ) _ _ HMul.hMul q9) q11
   have q13 := Eq.trans q12 (@zero_mul ℝ instMulZeroClassOfSemiring q11)
   have q14 := @congrArg _ (Op q1 (ActData.script D).K Gate → Prop) _ _ (Clears q6) q13
   have q15 := @List.map_nil (Fin (Param.cap u)) (Option (Fin (Param.cap u))) some
   have q16 := @congrArg _ ((Option (Fin (Param.cap u)) → Op q1 (ActData.script D).K Gate) → Op q1 (ActData.script D).K Gate) _ _ run q15
   have q17 := congrFun' q16 (fun i => term W l S i (S.z i σ) none)
   have q18 := @run_nil (Op q2.S (↥D.K) Gate) (Option (Fin (Param.cap u))) Op.instRingOfHIdxOfGroup.toMonoid (fun i => term W l S i (S.z i σ) none)
   have q19 := @Op.good_one q1 _ Gate _ Gate.instGroup q2.idx q6 q3
   have q20 := @Op.cost_one q1 _ Gate _ Gate.instGroup q2.idx q3 q6
   have q21 := Eq.mpr (id (congr q14 (Eq.trans q17 q18))) (@Clears.free _ _ _ _ _ _ q3 q19 q20)
   have q32 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q36 := @Distrib.rightDistribClass ℝ instDistribOfSemiring
   have q39 := @one_mul ℝ instMulZeroOneClassOfSemiring.toMulOneClass q11
   have q44 := fun (q22 : Fin (Param.cap u)) (q23 : List (Fin (Param.cap u))) (q24 : Clears q6 (Nat.cast (List.length q23) * q11) (run (List.map some q23) fun i => term W l S i (S.z i σ) none)) => have q25 := (@List.map_cons (Fin
     (Param.cap u)) (Option (Fin (Param.cap u))) some q22 q23 :); have q26 := (@congrArg _ Prop _ _ (fun _a => Clears q6 (Nat.cast (List.length (q22 :: q23)) * q11) (run _a fun i => term W l S i (S.z i σ) none)) q25 :);
     have q27 := (@run_cons (Op q1 (ActData.script D).K Gate) (Option (Fin (Param.cap u))) Op.instRingOfHIdxOfGroup.toMonoid (some q22) (List.map some q23) (fun i => term W l S i (S.z i σ) none) :); have q28 := (@congrArg _ Prop _ _
     (fun _a => Clears q6 (Nat.cast (List.length (q22 :: q23)) * q11) _a) q27 :); have q29 := (@congrArg _ Prop _ _ (fun _a => Clears q6 (Nat.cast _a * q11) ((fun i => term W l S i (S.z i σ) none) (some q22) * run (List.map some q23)
     fun i => term W l S i (S.z i σ) none)) (@List.length_cons (Fin (Param.cap u)) q22 q23) :); have q30 := (@Nat.cast_add ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne (List.length q23) 1 :); have q31 := (@congrArg _ Prop _ _
     (fun _a => Clears q6 (_a * q11) ((fun i => term W l S i (S.z i σ) none) (some q22) * run (List.map some q23) fun i => term W l S i (S.z i σ) none)) q30 :); have q33 := (@congrArg _ Prop _ _ (fun _a => Clears q6 ((Nat.cast
     (List.length q23) + _a) * q11) ((fun i => term W l S i (S.z i σ) none) (some q22) * run (List.map some q23) fun i => term W l S i (S.z i σ) none)) q32 :); have q34 := (@add_comm ℝ Real.instAddCommSemigroup.toAddCommMagma (Nat.cast
     (List.length q23)) 1 :); have q35 := (@congrArg _ Prop _ _ (fun _a => Clears q6 (_a * q11) ((fun i => term W l S i (S.z i σ) none) (some q22) * run (List.map some q23) fun i => term W l S i (S.z i σ) none)) q34 :);
     have q37 := (@add_mul _ _ _ q36 1 (Nat.cast (List.length q23)) q11 :); have q38 := (@congrArg _ Prop _ _ (fun _a => Clears q6 _a ((fun i => term W l S i (S.z i σ) none) (some q22) * run (List.map some q23) fun i => term W l S i
     (S.z i σ) none)) q37 :); have q40 := (@congrArg _ Prop _ _ (fun _a => Clears q6 (_a + Nat.cast (List.length q23) * q11) ((fun i => term W l S i (S.z i σ) none) (some q22) * run (List.map some q23) fun i => term W l S i
     (S.z i σ) none)) q39 :); have q41 := (@Clears.mul _ _ _ _ _ _ _ _ _ q3 (Spectator.fits q2) (@term_clears _ _ M D s W l S (some q22) σ h) q24 :); have q42 := (Eq.mpr (id q35) (Eq.mpr (id q38) (Eq.mpr (id q40) q41)) :);
     have q43 := (Eq.mpr (id q29) (Eq.mpr (id q31) (Eq.mpr (id q33) q42)) :); (Eq.mpr (id q26) (Eq.mpr (id q28) q43) :)
   have q45 := @List.rec (Fin (Param.cap u)) (fun L => Clears q6 (Nat.cast (List.length L) * q11) (run (List.map some L) fun i => term W l S i (S.z i σ) none)) q21 q44 (List.finRange (Param.cap u))
   have q46 := @Clears.mul _ _ _ _ _ _ _ _ _ q3 (Spectator.fits q2) (@term_clears _ _ M D s W l S none σ h) q45
   have q47 := @Op.good_gate q1 _ Gate _ Gate.instGroup q2.idx q6 q3 ((perm D l σ)⁻¹)
   have q48 := @Op.cost_gate q1 _ Gate _ Gate.instGroup q2.idx q3 q6 ((perm D l σ)⁻¹)
   have q49 := @Clears.mul _ _ _ _ _ _ _ _ _ q3 (Spectator.fits q2) q46 (@Clears.free _ _ _ _ _ _ q3 q47 q48)
   have q50 := @congrArg _ Prop _ _ (fun _a => _a + Nat.cast (List.length (List.finRange (Param.cap u))) * q11 + 0 ≤ s * Param.X u ^ 39) (share.eq_1 u s)
   have q51 := @congrArg _ Prop _ _ (fun _a => s * Param.X u ^ 38 + Nat.cast _a * q11 + 0 ≤ s * Param.X u ^ 39) (@List.length_finRange (Param.cap u))
   let q53 : ℝ := Nat.cast (Param.r u)
   let q54 := Real.log q53
   let q55 := q53 ^ 39 * s
   let q56 := Real.log q55
   let q57 := HeckeWeil.Money.scale 10000 q56
   have q58 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payLeaf 0 390000 q54)
   let q59 := Real.log (q53 ^ 39)
   let q60 := HeckeWeil.Money.scale 10000 q59
   let q61 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log 1) + q60
   let q62 : ℝ := Nat.cast u.t
   let q63 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q62
   let q64 := HeckeWeil.Money.scale 10000 q63
   let q65 := HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64
   let q66 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q65
   have q67 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payRight _ _ _ q61 _ q58)
   let q68 := Real.log (q53 ^ 38)
   let q69 := HeckeWeil.Money.scale 10000 (Real.log s) + HeckeWeil.Money.scale 10000 q68
   let q70 := q53 ^ 38 * s
   let q71 := HeckeWeil.Money.scale 10000 (Real.log q70)
   let q72 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q62)
   let q73 := HeckeWeil.Money.scale 10000 q72
   let q74 := q71 + q73
   let q75 := Real.log q63
   let q76 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q75
   let q77 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q76
   let q78 := Real.log q62
   let q79 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q78
   let q80 := q79 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q81 := q77 + q80
   let q82 := q69 + q74 + q81
   let q83 := HeckeWeil.Money.scale 0 q54
   let q84 := q83 + q57
   let q85 := q61 + (HeckeWeil.Money.scale 390000 q54 + q57)
   let q86 := q66 + q85
   have q87 := HeckeWeil.Money.payScale 10000 39 (q66 + (q61 + q84) + q82) (q86 + q82) q54 (HeckeWeil.Money.payLeft _ _ _ q82 _ q67)
   have q88 := HeckeWeil.Money.payRight _ _ _ q66 _ (@HeckeWeil.Money.payLeft 10000 q61 _ q84 q59 (@HeckeWeil.Money.payRight 10000 q60 _ _ q59 (@HeckeWeil.Money.payLeaf 10000 10000 q59)))
   have q89 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q53 39)
   have q90 := HeckeWeil.Money.payLe _ _ _ _ _ _ q87 (HeckeWeil.Money.payLeft _ _ _ q82 _ q88) q89
   have q91 := HeckeWeil.Money.payLeft _ _ _ q81 _ (@HeckeWeil.Money.payLeft 10000 _ q69 q74 q68 (@HeckeWeil.Money.payRight 10000 _ _ _ q68 (@HeckeWeil.Money.payLeaf 0 10000 q68)))
   let q92 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (Real.log 1) + HeckeWeil.Money.scale 20000 q59
   let q93 := q66 + (q92 + q84)
   have q94 := HeckeWeil.Money.payRight _ _ _ q66 _ (@HeckeWeil.Money.payRight 380000 q84 _ q92 q54 (@HeckeWeil.Money.payLeft 380000 q83 _ q57 q54 (@HeckeWeil.Money.payLeaf 0 380000 q54)))
   let q95 := HeckeWeil.Money.scale 0 q68
   let q96 := HeckeWeil.Money.scale 10000 (Real.log s) + q95
   let q97 := q96 + q74
   let q98 := q97 + q81
   let q99 := HeckeWeil.Money.scale 380000 q54
   let q100 := q99 + q57
   let q101 := q92 + q100
   let q102 := q66 + q101 + q98
   have q103 := HeckeWeil.Money.payScale 10000 38 (q93 + q98) q102 q54 (HeckeWeil.Money.payLeft _ _ _ q98 _ q94)
   have q104 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q53 38)
   have q105 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q93 _ q91) q103 q104
   have q106 := HeckeWeil.Money.payLeaf 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q106
   have q108 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q107)
   let q109 := HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q65
   let q110 := q109 + q101
   let q111 := q110 + q98
   have q112 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q111 q102 1
     (HeckeWeil.Money.payLeft _ _ _ q98 _ q108)
   have q113 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1) _ q113
   have q115 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q65 _ q114)
   have q116 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 1 q111
     (HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q65 + q101 + q98)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q98 _ q115)
   have q117 := HeckeWeil.Money.payLe _ _ _ _ _ _ q112 q116 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q118 := HeckeWeil.Money.payRight _ _ _ q97 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q80 _ q77 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ q79 _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 _)))
   have q119 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q115) (HeckeWeil.Money.payRight _ _ _ q110 _ q118) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q120 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q90 q105) (HeckeWeil.Money.stepLL _ _ _ q117 q119)
   have q121 := HeckeWeil.Money.payRight _ _ _ q109 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q92 _ q100 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 _)))
   let q122 := q77 + (q79 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q123 := q97 + q122
   have q124 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3402823669209384634633746074317682114560000 _) (HeckeWeil.Money.payLeft _ _ _ q123 _ q121) (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 10000 q63)
   have q126 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q125
   let q127 := HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log 1) + HeckeWeil.Money.scale 20000 q59 + q100
   have q128 := HeckeWeil.Money.payLeft _ _ _ q123 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q126)
   have q129 := HeckeWeil.Money.payRight _ _ _ q96 _ (@HeckeWeil.Money.payRight 10000 q73 _ q71 q72 (@HeckeWeil.Money.payLeaf 10000 10000 q72))
   let q130 := HeckeWeil.Money.scale 0 q63
   let q131 := HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130
   let q132 := HeckeWeil.Money.scale 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q131
   let q133 := q132 + q127
   have q134 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q129)
   have q135 := HeckeWeil.Money.NormLemma.ticomm q62 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q136 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q137 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q135 q136)
   have q138 := HeckeWeil.Money.stepLL _ _ _ q124 (HeckeWeil.Money.payLe _ _ _ _ _ _ q128 q134 q137)
   have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 10000 10000 q59)
   have q140 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q100 _ q139)
   let q141 := HeckeWeil.Money.scale 0 (Real.log s)
   let q142 := q141 + q95
   let q143 := HeckeWeil.Money.scale 20000 q72
   let q144 := q71 + q143
   let q145 := q142 + q144 + q122
   have q146 := HeckeWeil.Money.payLeft _ _ _ q95 _ (HeckeWeil.Money.payLeaf 0 10000 (Real.log s))
   have q147 := HeckeWeil.Money.payLeft 10000 (q142 + q144) (q96 + q144) q122 (Real.log s) (HeckeWeil.Money.payLeft _ _ _ q144 _ q146)
   have q148 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q140) (HeckeWeil.Money.payRight _ _ _ q133 _ q147)
   have q149 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payLeaf 10000 10000 q56)
   let q150 := HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log 1) + q60
   have q151 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q150 _ q149)
   have q152 := HeckeWeil.Money.DB.rpPos _ q62 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q153 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q62)
   have q154 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q153
   have q155 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q154
   have q156 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q53) q155
   have q157 := HeckeWeil.Money.Translate.yes _ _ q156 (Param.r_eq u)
   have q158 := HeckeWeil.Money.stepTL _ _ _ q152 (HeckeWeil.Money.flipEq _ _ q157)
   have q159 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q53 19) q158
   have q160 := HeckeWeil.Money.DB.mulPP _ _ q159 (@pos E u D s W)
   have q161 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q160)
   have q162 := HeckeWeil.Money.payLe _ _ _ _ _ _ q148 (HeckeWeil.Money.payLeft _ _ _ q145 _ q151) q161
   have q163 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payLeft 10000 _ q71 q143 _ (@HeckeWeil.Money.payLeaf 0 10000 _))
   let q164 := HeckeWeil.Money.scale 20000 q56
   let q165 := q150 + (q99 + q164)
   let q166 := q132 + q165
   have q167 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q163)
   have q168 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payLeaf 0 10000 q68)
   let q169 := HeckeWeil.Money.scale 0 (Real.log q70)
   let q170 := q169 + q143
   have q171 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q168)
   have q172 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 q68) _ (HeckeWeil.Money.payLeaf 0 10000 (Real.log s))
   have q173 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q172)
   have q174 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q166 _ q171) (HeckeWeil.Money.payRight _ _ _ q166 _ q173)
   have q175 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 38 q158) (@pos E u D s W)
   have q176 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q175)
   have q177 := HeckeWeil.Money.stepLL _ _ _ q162 (HeckeWeil.Money.payLe _ _ _ _ _ _ q167 q174 q176)
   have q178 := HeckeWeil.Money.stepLL _ _ _ q120 (HeckeWeil.Money.stepLL _ _ _ q138 q177)
   have q179 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q180 := HeckeWeil.Money.scale 0 q78
   let q181 := q180 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q182 := HeckeWeil.Money.payLeft _ _ _ q181 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q179)
   let q183 := q69 + q170
   have q184 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payRight _ _ _ q183 _ q182)
   have q185 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 q78
   have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q185
   have q187 := HeckeWeil.Money.payRight _ _ _ q183 _ (HeckeWeil.Money.payRight _ _ _ q77 _ q186)
   have q188 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q184 (HeckeWeil.Money.payRight _ _ _ q166 _ q187)
   have q189 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q75
   have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q189
   have q191 := HeckeWeil.Money.payRight _ _ _ q183 _ (HeckeWeil.Money.payLeft _ _ _ q181 _ q190)
   have q200 := fun (q192 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q193 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q195 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q192 :); have q196 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q193 :); have q199 := (fun (q194 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q197 := (HeckeWeil.Money.stepTL _ _ _ q196 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q194) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q195 q197) :) :);
     (HeckeWeil.Money.refuteLe _ _ q199 :)
   have q201 := HeckeWeil.Money.protectCut _ q200 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q202 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q203 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q204 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q203
   have q205 := HeckeWeil.Money.NormLemma.tr _ _ _ q204 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q206 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q205
   have q207 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q206) (HeckeWeil.Money.NormLemma.rr q62)
   have q208 := HeckeWeil.Money.Translate.yes _ _ q207 (Param.t_big u)
   have q209 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q208
   have q210 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q201 q209)
   have q211 := HeckeWeil.Money.payLe _ _ _ _ _ _ q188 (HeckeWeil.Money.payRight _ _ _ q166 _ q191) (HeckeWeil.Money.flipEq _ _ q210)
   have q212 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 235849708512902449026464940410958547360153599999999999999999999999999999999999999999999999999999997898201737616418535255755037033701809345207132548 1
   have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q212
   have q214 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q131 _ q213)
   let q215 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 q75
   let q216 := q183 + (q215 + q181)
   let q217 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q131 + q165 + q216
   have q218 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678864108 6931 q217 (q166 + q216) 1
     (HeckeWeil.Money.payLeft _ _ _ q216 _ q214)
   have q219 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q220 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q219)
   have q221 := HeckeWeil.Money.payLeft _ _ _ q216 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q220)
   let q222 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 680564733841876926926749214863536422911999999999999999999999999999999999999999999999999999999999993935521684971726798002084083811770112252174970000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130) + q165 + q216
   have q223 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678864108 10000 q217 q222 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q221
   have q224 := HeckeWeil.Money.payLt _ _ _ _ _ _ q218 q223 HeckeWeil.Money.LogConst.lower
   have q225 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533890000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q225)
   have q227 := HeckeWeil.Money.payLeft _ _ _ q216 _ (HeckeWeil.Money.payLeft _ _ _ q165 _ q226)
   let q228 := HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130
   let q229 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q228 + q165 + q216
   have q230 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546353389 10000 q229 q222 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q227
   have q231 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1
   have q232 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q231
   have q233 := HeckeWeil.Money.payLeft _ _ _ q165 _ (HeckeWeil.Money.payLeft _ _ _ q228 _ q232)
   let q234 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q228
   let q235 := q234 + q165
   have q236 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546353389 6932 q229 (q235 + q216) 1
     (HeckeWeil.Money.payLeft _ _ _ q216 _ q233)
   have q237 := HeckeWeil.Money.payLt _ _ _ _ _ _ q230 q236 HeckeWeil.Money.LogConst.upper
   have q238 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q239 := HeckeWeil.Money.payRight _ _ _ q215 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q238)
   have q240 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payRight _ _ _ q183 _ q239)
   have q241 := HeckeWeil.Money.payRight _ _ _ q235 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ q183 q78 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q80 q215 q78
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q180 q79 _ q78 q185)))
   have q242 := HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q241 (@HeckeWeil.Money.DB.logPosLe _ q62 (@Real.exp_pos _) q208)
   have q243 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q211 q224) (HeckeWeil.Money.stepTL _ _ _ q237 q242)
   let q244 := q215 + q80
   have q245 := HeckeWeil.Money.payLeft _ _ _ q244 _ (@HeckeWeil.Money.payRight 10000 _ q170 q69 q72 (@HeckeWeil.Money.payRight 10000 q73 q143 q169 q72 (@HeckeWeil.Money.payLeaf 10000 10000 q72)))
   have q246 := HeckeWeil.Money.payRight _ _ _ q234 _ (@HeckeWeil.Money.payRight 10000 _ _ q150 q54 (@HeckeWeil.Money.payLeft 10000 q99 _ q164 q54 (@HeckeWeil.Money.payLeaf 380000 10000 q54)))
   let q247 := q69 + (q169 + q73)
   let q248 := q247 + q244
   have q249 := HeckeWeil.Money.DB.logPosLe _ _ q152 (HeckeWeil.Money.flipEq _ _ q157)
   have q250 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q235 _ q245) (HeckeWeil.Money.payLeft _ _ _ q248 _ q246) q249
   have q251 := HeckeWeil.Money.payLeaf 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 3402823669209384634633746074317682114560000 1
   have q252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q251
   let q253 := HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967975220377023590233023967908567070099304760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130
   let q254 := HeckeWeil.Money.scale 390000 q54 + q164
   let q255 := q150 + q254
   have q256 := HeckeWeil.Money.payLeft _ _ _ q255 _ (HeckeWeil.Money.payLeft _ _ _ q253 _ q252)
   have q257 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q248 _ q75 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q244 q247 q75
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q215 q80 q75 q190))) (HeckeWeil.Money.payLeft _ _ _ q248 _ q256)
   have q258 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788641080000 435561429658801233233119497512663310663680000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q259 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q258)
   have q260 := HeckeWeil.Money.payLeft _ _ _ q248 _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q259)
   let q261 := q234 + q255 + q248
   have q262 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 128 q261
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898208543263756954025024304525850444709436252548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q253 + q255 + q248) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q260
   have q263 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q257 (HeckeWeil.Money.payNeg _ _ _ _ q262)
   let q264 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q253 + q255
   let q265 := q247 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q76 + q80)
   let q266 := q75 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q267 := HeckeWeil.Money.payScale 10000 340282366920938463463374607431768211456 (q264 + q265) q261 q266 q263
   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967975220377023590233023967908567070099304760000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 10000 q63)
   have q269 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q268
   have q270 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q269)
   have q271 := HeckeWeil.Money.payLe _ _ _ _ _ _ q267 q270 (@HeckeWeil.Money.Bridge.tangent _ q63 q75 (@HeckeWeil.Money.Bridge.right q63) 128 (HeckeWeil.Money.DB.mulPP _ _ q201 q209))
   have q272 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 (Real.log 1)
   have q273 := HeckeWeil.Money.payLeft _ _ _ q254 _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q272)
   let q274 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967975220377023590233023967908567070099304760000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64)
   have q275 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payRight _ _ _ q274 _ q273)
   have q276 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967975220377023590233023967908567070099304760000 6805647338418769269267492148635364229120000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q277 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q64 _ q276)
   let q278 := q61 + q254
   have q279 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q278 _ q277)
   let q280 := HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533880000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q64)
   let q281 := q280 + q278
   have q282 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 2 (q274 + q278 + q265) (q281 + q265) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q279
   have q283 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q282 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q265 _ q281 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ q81 q247 _
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q77 q80 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q179))))
   have q284 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q290 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q294 := fun (q285 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q286 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q288 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q285 :); have q289 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q286 :); have q293 := (fun (q287 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q291 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q290 q287 :); have q292 := (HeckeWeil.Money.stepTT _ _ _ q288 (HeckeWeil.Money.stepTT _ _ _ q289 q291) :);
     (HeckeWeil.Money.crash _ q292 :) :); (HeckeWeil.Money.refuteLt _ _ q293 :)
   have q295 := HeckeWeil.Money.protectCut _ q294 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q296 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q284 2) HeckeWeil.Money.DB.onePos q295
   have q297 := HeckeWeil.Money.payRight _ _ _ q280 _ (@HeckeWeil.Money.payRight 10000 _ q254 q61 q56 (@HeckeWeil.Money.payRight 10000 q57 q164 _ q56 (HeckeWeil.Money.payLeaf 10000 10000 q56)))
   let q298 := q247 + q81
   have q299 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967982026024362009002293235400715705463533880000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q300 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 235883736749594542872811277871701724181299199999999999999999999999999999999999999999999999999999997898205140440087744640389670779776127027321692548 1 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q64 _ q299)
   have q301 := HeckeWeil.Money.payLeft _ _ _ q298 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q300)
   have q302 := HeckeWeil.Money.payScale 10000 1 (q280 + q85 + q298) (q86 + q298) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q301
   have q303 := HeckeWeil.Money.payLeft _ _ _ q81 _ (@HeckeWeil.Money.payRight 10000 _ q74 q69 _ (@HeckeWeil.Money.payLeft 10000 q169 q71 q73 _ (@HeckeWeil.Money.payLeaf 0 10000 _)))
   have q304 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q302 (HeckeWeil.Money.payRight _ _ _ q86 _ q303)
   let q306 := q10⁻¹
   let q307 := q306 * (q10 * s)
   let q308 := q70 + q307
   let q311 := HeckeWeil.Money.scale 2 q307
   let q313 := HeckeWeil.Money.scale 2 q70
   let q314 := HeckeWeil.Money.scale 0 q308
   let q315 := q314 + HeckeWeil.Money.scale 2 q55
   have q316 := HeckeWeil.Money.payLeft _ _ _ q315 _ (@HeckeWeil.Money.payLeft 2 q313 _ q311 q70 (@HeckeWeil.Money.payLeaf 2 2 q70))
   let q317 := HeckeWeil.Money.scale 4 q70
   have q318 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payLeaf 2 2 q307)
   have q319 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q316 (HeckeWeil.Money.payLeft _ _ _ q315 _ q318)
   have q321 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payLeaf 0 2 q55)
   let q322 := q317 + HeckeWeil.Money.scale 4 q307
   have q323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q55) _ (HeckeWeil.Money.payLeaf 0 2 q308)
   let q325 := q317 + q311
   let q326 := HeckeWeil.Money.scale 2 q308
   let q327 := q326 + HeckeWeil.Money.scale 0 q55
   have q328 := HeckeWeil.Money.payScale 1 2 (q325 + q327) (q322 + q327) q307 (@HeckeWeil.Money.payLeft 2 _ q322 _ q307 q318)
   have q329 := HeckeWeil.Money.payRight _ _ _ q325 _ (@HeckeWeil.Money.payRight 1 _ _ q326 q55 (@HeckeWeil.Money.payLeaf 0 1 q55))
   let q330 := q326 + HeckeWeil.Money.scale 1 q55
   have q331 := HeckeWeil.Money.payScale 1 2 (q313 + q311 + q330) (q325 + q330) q70 (@HeckeWeil.Money.payLeft 2 _ q325 _ q70 (@HeckeWeil.Money.payLeft 2 q313 q317 q311 q70 (@HeckeWeil.Money.payLeaf 2 2 q70)))
   have q336 := fun (q305 : q308 = q308) (q309 : q55 < q308) (q310 : q311 < q55) => have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q308 (@HeckeWeil.Money.payLeft 2 _ _ _ q308
     (@HeckeWeil.Money.payLeaf 0 2 q308))) q319 (HeckeWeil.Money.weakenEq _ _ q305) :); have q324 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q322 _ q321) (HeckeWeil.Money.payRight _ _ _ q322 _ q323) q309 :);
     have q335 := (fun (q312 : q313 < q55) => have q332 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q331 (@HeckeWeil.Money.payRight 1 q330 _ _ q55 (@HeckeWeil.Money.payRight 1 _ _ q326 q55 (@HeckeWeil.Money.payLeaf 1 1 q55))) q312 :);
     have q333 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q328 q329 q310) q332 :); have q334 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q320 q324) q333 :); (HeckeWeil.Money.crash _ q334 :) :);
     (HeckeWeil.Money.refuteLt _ _ q335 :)
   have q337 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q53) (HeckeWeil.Money.NormLemma.qp_nat 37)
   have q338 := HeckeWeil.Money.NormLemma.tr _ _ _ q337 (HeckeWeil.Money.NormLemma.rpnat q53 37)
   have q339 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q53 (Nat.cast (OfNat.ofNat (nat_lit 38)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 38) q338
   have q340 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q339
   have q341 := HeckeWeil.Money.NormLemma.tr _ _ _ q340 (HeckeWeil.Money.NormLemma.ticomm s (q53 ^ 38))
   have q342 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s q10) (HeckeWeil.Money.NormLemma.ticomm s q306)
   have q343 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) q342
   have q344 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm q10 (q306 * s)) (@HeckeWeil.Money.NormLemma.tr _ _ q307 (@HeckeWeil.Money.NormLemma.tiass q306 s q10) (@HeckeWeil.Money.NormLemma.co₂ _ q306 q306 _ _
     (@HeckeWeil.Money.NormLemma.rr q306) (@HeckeWeil.Money.NormLemma.ticomm s q10)))
   have q345 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q341 (HeckeWeil.Money.NormLemma.tr _ _ _ q343 q344)
   have q346 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q345 (HeckeWeil.Money.NormLemma.rr 0)
   have q347 := HeckeWeil.Money.NormLemma.tr _ _ _ q346 (HeckeWeil.Money.NormLemma.pl0 q308)
   have q348 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q53) (HeckeWeil.Money.NormLemma.qp_nat 38)
   have q349 := HeckeWeil.Money.NormLemma.tr _ _ _ q348 (HeckeWeil.Money.NormLemma.rpnat q53 38)
   have q350 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q53 (Nat.cast (OfNat.ofNat (nat_lit 39)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 39) q349
   have q351 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q350
   have q352 := HeckeWeil.Money.NormLemma.tr _ _ _ q351 (HeckeWeil.Money.NormLemma.ticomm s (q53 ^ 39))
   let q355 := Real.log q307
   let q356 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q355
   have q361 := fun (q354 : q356 < q56) (q357 : 0 < q55) => have q360 := (fun (q358 : q55 ≤ q311) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q55 q56 (HeckeWeil.Money.Bridge.right q55) _ q311 q356
     (@HeckeWeil.Money.Bridge.dyadic _ q307 q355 (@HeckeWeil.Money.Bridge.right q307) 1) q357 q358) q354 :); (HeckeWeil.Money.refuteLe _ _ q360 :)
   let q363 := Real.log q306
   let q364 := Real.log q10
   let q365 := Real.log (q10 * s)
   let q366 := q363 + q365
   have q385 := HeckeWeil.Money.payLeaf 0 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q54
   let q386 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q56
   let q387 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log s)
   let q388 := q386 + q387
   let q389 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q59
   let q390 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q389
   have q391 := HeckeWeil.Money.payRight _ _ _ q390 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q385)
   let q392 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q63
   let q393 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q392
   let q394 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q393
   let q395 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q364
   let q396 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q363 + q395
   let q397 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q365
   let q398 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q355
   let q399 := q397 + q398
   let q400 := q396 + q399
   let q401 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q72
   let q402 := q401 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q403 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q75
   let q404 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q78
   let q405 := q404 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q406 := q403 + q405
   let q407 := q402 + q406
   let q408 := q400 + q407
   have q409 := HeckeWeil.Money.payLeft _ _ _ q408 _ (HeckeWeil.Money.payRight _ _ _ q394 _ q391)
   let q410 := q83 + q388
   let q411 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q54
   let q412 := q411 + q388
   let q413 := q390 + q412
   let q414 := q394 + q413
   have q415 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 39 (q394 + (q390 + q410) + q408) (q414 + q408) q54 q409
   have q416 := HeckeWeil.Money.payRight _ _ _ q394 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q390 _ q410 q59
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q389 _ _ q59
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q59)))
   have q418 := HeckeWeil.Money.payLeft _ _ _ q407 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q396 q399 q363
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q395 q363
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q363)))
   let q419 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q59
   let q420 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q419 + q410
   let q421 := q394 + q420
   have q422 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q364
   let q423 := HeckeWeil.Money.scale 0 q363
   have q424 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payRight _ _ _ q423 _ q422)
   have q425 := HeckeWeil.Money.payRight _ _ _ q421 _ (HeckeWeil.Money.payLeft _ _ _ q407 _ q424)
   have q427 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q427
   have q429 := HeckeWeil.Money.payLeft _ _ _ q420 _ (HeckeWeil.Money.payLeft _ _ _ q393 _ q428)
   let q430 := q423 + HeckeWeil.Money.scale 0 q364
   let q431 := q430 + q399
   let q432 := q431 + q407
   let q433 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q393
   let q434 := q433 + q420
   let q435 := q434 + q432
   have q436 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q435 (q421 + q432) 1
     (HeckeWeil.Money.payLeft _ _ _ q432 _ q429)
   have q437 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q438 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q437
   have q439 := HeckeWeil.Money.payLeft _ _ _ q420 _ (HeckeWeil.Money.payLeft _ _ _ q393 _ q438)
   have q440 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q435 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q393 + q420 + q432)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q432 _ q439)
   have q442 := HeckeWeil.Money.payRight _ _ _ q402 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q405 _ q403 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q404 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q443 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payRight _ _ _ q431 _ q442)
   have q446 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
   have q447 := HeckeWeil.Money.payLeft _ _ _ q410 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q446)
   let q448 := q403 + (q404 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q449 := q431 + (q402 + q448)
   have q450 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payRight _ _ _ q433 _ q447)
   have q452 := HeckeWeil.Money.payLeaf 0 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q63
   have q453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q452
   have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q453
   let q455 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q419
   let q456 := q455 + q410
   have q457 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q456 _ q454)
   have q458 := HeckeWeil.Money.payRight _ _ _ q431 _ (@HeckeWeil.Money.payLeft 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q402 _ q448 q72
     (@HeckeWeil.Money.payLeft 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q401 _ _ q72
     (@HeckeWeil.Money.payLeaf 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q72)))
   let q459 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130)
   have q460 := HeckeWeil.Money.payRight _ _ _ (q459 + q456) _ q458
   have q462 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q59
   have q463 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)) _ q462
   have q464 := HeckeWeil.Money.payLeft _ _ _ (q83 + (q386 + q141)) _ q463
   let q465 := HeckeWeil.Money.scale 663550615495830003753580484491948012339199999999999999999999999999999999999999999999999999999999994086702334947361338549592154401556093237985280 q72
   let q466 := q465 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q467 := q466 + q448
   let q468 := q431 + q467
   have q469 := HeckeWeil.Money.payLeft _ _ _ q468 _ (HeckeWeil.Money.payRight _ _ _ q459 _ q464)
   have q470 := HeckeWeil.Money.payRight _ _ _ q455 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q388 q83 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q141 q387 q386 _
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _)))
   have q471 := HeckeWeil.Money.payLeft _ _ _ q468 _ (HeckeWeil.Money.payRight _ _ _ q459 _ q470)
   have q472 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q56
   have q473 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q141 _ q472)
   let q474 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q389
   have q475 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payRight _ _ _ q474 _ q473)
   have q477 := HeckeWeil.Money.payLeft _ _ _ q467 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q399 q430 q365
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q397 q398 q365
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q365)))
   let q478 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q56
   let q479 := q459 + (q474 + (q83 + (q478 + q141)))
   have q480 := HeckeWeil.Money.payRight _ _ _ q474 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q83 _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q141 q387 q478 _
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _)))
   let q481 := q423 + q395
   let q482 := HeckeWeil.Money.scale 0 q365
   have q483 := HeckeWeil.Money.payLeft _ _ _ (q481 + (q482 + q398) + q467) _ (HeckeWeil.Money.payRight _ _ _ q459 _ q480)
   have q484 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q479 q364
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q467 q364
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q430 _ _ q364 (HeckeWeil.Money.payRight _ _ _ q423 _ q422)))) q483
   have q487 := HeckeWeil.Money.payRight _ _ _ q481 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q398 q482 q355
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q355))
   let q488 := q478 + q387
   let q489 := q474 + (q83 + q488)
   let q490 := q459 + q489
   have q491 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payLeft _ _ _ q467 _ q487)
   let q492 := HeckeWeil.Money.scale 0 q355
   have q493 := HeckeWeil.Money.payLeft _ _ _ (q482 + q492) _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q423 _ q395 q363
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q363))
   have q494 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payLeft _ _ _ q467 _ q493)
   have q495 := HeckeWeil.Money.payLeft _ _ _ q467 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q396 q365
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q482 q397 q492 q365
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q365)))
   have q496 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q494 (HeckeWeil.Money.payRight _ _ _ q490 _ q495)
   have q498 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q499 := q180 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q500 := HeckeWeil.Money.payLeft _ _ _ (q403 + q499) _ (HeckeWeil.Money.payRight _ _ _ q465 _ q498)
   let q501 := q396 + (q397 + q492)
   have q502 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q500)
   have q503 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q78
   have q504 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q503
   have q505 := HeckeWeil.Money.payRight _ _ _ q466 _ (HeckeWeil.Money.payRight _ _ _ q403 _ q504)
   have q506 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q505)
   have q507 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q75
   let q508 := q465 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q509 := HeckeWeil.Money.payRight _ _ _ q508 _ (HeckeWeil.Money.payLeft _ _ _ q499 _ q507)
   have q510 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q501 _ q509)
   have q512 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q513 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q512)
   let q514 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q75
   let q515 := q501 + (q508 + (q514 + q499))
   have q516 := HeckeWeil.Money.payLeft _ _ _ q515 _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q513)
   let q517 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130
   let q518 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q517 + q489 + q515
   have q519 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q518 (q490 + q515) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q516
   have q520 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q521 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q520
   have q522 := HeckeWeil.Money.payLeft _ _ _ q489 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q521)
   let q523 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q517
   let q524 := q523 + q489
   have q525 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q518 (q524 + q515) 1
     (HeckeWeil.Money.payLeft _ _ _ q515 _ q522)
   have q526 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q527 := HeckeWeil.Money.payRight _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q526)
   have q528 := HeckeWeil.Money.payRight _ _ _ q501 _ (HeckeWeil.Money.payRight _ _ _ q508 _ q527)
   have q529 := HeckeWeil.Money.payRight _ _ _ q501 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q508 q78 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q405 q514 q78
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q180 q404 _ q78 q503)))
   have q533 := HeckeWeil.Money.payLeaf 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q72
   have q534 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q533
   let q535 := q514 + q405
   have q536 := HeckeWeil.Money.payRight _ _ _ q501 _ (HeckeWeil.Money.payLeft _ _ _ q535 _ q534)
   let q537 := q401 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q538 := q501 + (q537 + q535)
   have q539 := HeckeWeil.Money.payLeft _ _ _ q538 _ (@HeckeWeil.Money.payRight 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q489 _ q523 q54
     (@HeckeWeil.Money.payRight 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 _ _ q474 q54
     (@HeckeWeil.Money.payLeft 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618992640 q83 q411 q488 q54 q385)))
   have q541 := HeckeWeil.Money.payLeaf 0 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 q63
   have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q541
   have q543 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q542
   let q544 := q474 + (q411 + q488)
   have q545 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payLeft _ _ _ q544 _ q543)
   let q547 := HeckeWeil.Money.scale 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 q63
   let q548 := HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q547
   let q549 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q548 + q544
   have q550 := HeckeWeil.Money.payRight _ _ _ q549 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q501 q75 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q406 q535 q537 q75
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q403 q514 q405 q75 q507)))
   have q551 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q552 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q551
   have q553 := HeckeWeil.Money.payLeft _ _ _ q544 _ (HeckeWeil.Money.payLeft _ _ _ q548 _ q552)
   have q554 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q550 (HeckeWeil.Money.payLeft _ _ _ q538 _ q553)
   have q555 := HeckeWeil.Money.payLeaf 0 75482795759870253719299608918944551738015744 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q556 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q547 _ q555)
   have q557 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payLeft _ _ _ q544 _ q556)
   let q558 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q547) + q544 + q538
   have q559 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q558
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q548 + q544 + q538) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q557
   have q560 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q554 (HeckeWeil.Money.payNeg _ _ _ _ q559)
   let q561 := q537 + q406
   let q562 := q501 + q561
   have q563 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q549 + q562) q558 q266 q560
   have q564 := HeckeWeil.Money.payLeaf 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 1733 q63
   have q565 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q564
   have q566 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q565
   have q567 := HeckeWeil.Money.payLeft _ _ _ q562 _ (HeckeWeil.Money.payLeft _ _ _ q544 _ q566)
   let q568 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q392)
   have q569 := HeckeWeil.Money.payRight _ _ _ q568 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q412 _ q474 q56
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q388 q488 q411 q56
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q386 q478 q387 q56 q472)))
   have q570 := HeckeWeil.Money.payLeaf 75482795759870253719299608918944551738015744 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q571 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q570)
   let q572 := q474 + q412
   have q573 := HeckeWeil.Money.payLeft _ _ _ q562 _ (HeckeWeil.Money.payLeft _ _ _ q572 _ q571)
   let q574 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q392)
   let q575 := q574 + q572
   have q576 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q568 + q572 + q562) (q575 + q562) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q573
   have q577 := HeckeWeil.Money.payLeft _ _ _ q561 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q399 q396 q355
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q492 q398 q397 q355
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q355)))
   have q578 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q576 (HeckeWeil.Money.payRight _ _ _ q575 _ q577)
   have q580 := HeckeWeil.Money.payLeft _ _ _ q412 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q389 _ q446)
   let q581 := q400 + q561
   have q582 := HeckeWeil.Money.payLeft _ _ _ q581 _ (HeckeWeil.Money.payRight _ _ _ q574 _ q580)
   have q583 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q584 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q392 _ q583)
   have q585 := HeckeWeil.Money.payLeft _ _ _ q581 _ (HeckeWeil.Money.payLeft _ _ _ q413 _ q584)
   have q586 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q574 + q413 + q581) (q414 + q581) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q585
   have q587 := HeckeWeil.Money.payLeft _ _ _ q406 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q401 _ q498)
   have q588 := HeckeWeil.Money.payRight _ _ _ q414 _ (HeckeWeil.Money.payRight _ _ _ q400 _ q587)
   have q596 := fun (q362 : q59 = HeckeWeil.Money.scale 39 q54 → q363 = -q364 → q72 = q63 → q56 = q59 + Real.log s → q365 = q364 + Real.log s → q355 = q366 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q72 ≤ q54 → 0 < q63 → q56 ≤ q356 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q367 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q266 ≤ q63)
     (q368 : q75 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q78) (q369 : 0 < q63) (q370 : q355 = q366) (q371 : q365 = q364 + Real.log s) (q372 : q56 = q59 + Real.log s) (q373 : q72 ≤ q54) (q374 : q72 = q63) (q375 : Real.log
     (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q78) (q376 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q377 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q378 : Real.log 1 = 0) (q379 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q380 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q381 : q363 = -q364) (q382 : q59 = HeckeWeil.Money.scale 39 q54) (q383 : @LT.lt ℝ _ 0 1) => have q417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q415 (HeckeWeil.Money.payLeft _ _ _ q408 _ q416) (HeckeWeil.Money.flipEq _ _ q382) :);
     have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q421 _ q418) (HeckeWeil.Money.payNeg _ _ _ _ q425) (HeckeWeil.Money.weakenEq _ _ q381) :); have q441 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q436 q440
     (@HeckeWeil.Money.flipEq _ _ q380) :); have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q432 _ q439) q443 (@HeckeWeil.Money.flipEq _ _ q379) :); have q445 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q417 q426) (HeckeWeil.Money.stepLL _ _ _ q441 q444) :); have q451 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q450
     (HeckeWeil.Money.flipEq _ _ q378) :); have q461 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q457 q460 (HeckeWeil.Money.flipEq _ _ q374) :); have q476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q469 q471)
     (HeckeWeil.Money.payLeft _ _ _ q468 _ q475) (@HeckeWeil.Money.flipEq q56 _ q372) :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q479 _ q477) q484 (HeckeWeil.Money.weakenEq _ _ q371) :);
     have q486 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q451 q461) (HeckeWeil.Money.stepLL _ _ _ q476 q485) :); have q497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q491 q496 (HeckeWeil.Money.weakenEq _ _ q370) :);
     have q511 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q502 q506) q510 (@HeckeWeil.Money.flipEq q75 _ q368) :); have q530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q524 _ q528)
     (HeckeWeil.Money.payRight _ _ _ q524 _ q529) q375 :); have q531 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q519 q525 q376) q530 :); have q532 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q497 q511) q531 :); have q540 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q524 _ q536) q539 q373 :); have q546 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 331775307747915001876790242245974006169599999999999999999999999999999999999999999999999999999999997043351167473680669274796077200778046618990907 _) q545 q369 :); have q595 := (fun (q384 : q56 ≤ q356) =>
     have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q562 _ q569) q578 q384 :); have q589 := (q362 q382 q381 q374 q372 q371 q370 q377 q373 q369 q384 :); have q590 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q284 2) q383 q589 :); have q591 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q582
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q586 q588) q590 :); have q592 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q563 q567 q367) (HeckeWeil.Money.stepLL _ _ _ q579 q591) :);
     have q593 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q540 q546) q592 :); have q594 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q445 q486) (HeckeWeil.Money.stepTT _ _ _ q532 q593) :);
     (HeckeWeil.Money.crash _ q594 :) :); (HeckeWeil.Money.refuteLe _ _ q595 :)
   let q608 := HeckeWeil.Money.scale 17724 q56
   have q609 := HeckeWeil.Money.payLeft _ _ _ q608 _ (HeckeWeil.Money.payLeaf 0 691236 q54)
   let q610 := HeckeWeil.Money.scale 17724 q59
   let q611 := HeckeWeil.Money.scale 691236 q63
   let q612 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q611
   let q613 := HeckeWeil.Money.scale 6931 1 + q612
   have q614 := HeckeWeil.Money.payRight _ _ _ q613 _ (HeckeWeil.Money.payRight _ _ _ q610 _ q609)
   let q615 := HeckeWeil.Money.scale 17724 (Real.log s)
   let q616 := HeckeWeil.Money.scale 17724 q364
   let q617 := q615 + (HeckeWeil.Money.scale 17724 q363 + q616)
   let q618 := HeckeWeil.Money.scale 17724 q365
   let q619 := HeckeWeil.Money.scale 17724 q355
   let q620 := HeckeWeil.Money.scale 691236 q72
   let q621 := q618 + (q619 + q620)
   let q622 := q617 + q621
   let q623 := q83 + q608
   let q624 := HeckeWeil.Money.scale 691236 q54
   let q625 := q610 + (q624 + q608)
   have q626 := HeckeWeil.Money.payScale 17724 39 (q613 + (q610 + q623) + q622) (q613 + q625 + q622) q54 (HeckeWeil.Money.payLeft _ _ _ q622 _ q614)
   have q627 := HeckeWeil.Money.payLeft _ _ _ q622 _ (@HeckeWeil.Money.payRight 17724 _ _ q613 q59 (@HeckeWeil.Money.payLeft 17724 q610 _ q623 q59 (@HeckeWeil.Money.payLeaf 17724 17724 q59)))
   have q629 := HeckeWeil.Money.payLeft _ _ _ q616 _ (HeckeWeil.Money.payLeaf 0 17724 q363)
   have q630 := HeckeWeil.Money.payLeft _ _ _ q621 _ (HeckeWeil.Money.payRight _ _ _ q615 _ q629)
   let q631 := HeckeWeil.Money.scale 35448 q59 + q623
   let q632 := q613 + q631
   have q633 := HeckeWeil.Money.payRight _ _ _ q423 _ (HeckeWeil.Money.payLeaf 0 17724 q364)
   have q634 := HeckeWeil.Money.payLeft _ _ _ q621 _ (HeckeWeil.Money.payRight _ _ _ q615 _ q633)
   have q635 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q632 _ q634)
   have q637 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 691236 q63)
   have q638 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q637
   let q639 := q615 + q430
   have q640 := HeckeWeil.Money.payLeft _ _ _ (q639 + q621) _ (HeckeWeil.Money.payLeft _ _ _ q631 _ q638)
   have q641 := HeckeWeil.Money.payRight _ _ _ q639 _ (@HeckeWeil.Money.payRight 691236 _ _ q618 q72 (@HeckeWeil.Money.payRight 691236 q620 _ q619 q72 (@HeckeWeil.Money.payLeaf 691236 691236 q72)))
   let q642 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130
   let q643 := HeckeWeil.Money.scale 6931 1 + q642
   let q644 := q643 + q631
   let q646 := q141 + q430
   let q647 := HeckeWeil.Money.scale 1382472 q72
   let q648 := q619 + q647
   let q649 := q618 + q648
   let q650 := q646 + q649
   have q651 := HeckeWeil.Money.payLeft _ _ _ q650 _ (@HeckeWeil.Money.payRight 17724 _ q631 q643 q59 (@HeckeWeil.Money.payLeft 17724 q610 _ q623 q59 (@HeckeWeil.Money.payLeaf 17724 17724 q59)))
   have q652 := HeckeWeil.Money.payLeft _ _ _ q430 _ (HeckeWeil.Money.payLeaf 0 17724 (Real.log s))
   have q653 := HeckeWeil.Money.payRight 17724 q650 (q639 + q649) q644 (Real.log s) (HeckeWeil.Money.payLeft _ _ _ q649 _ q652)
   have q654 := HeckeWeil.Money.payRight _ _ _ q643 _ (@HeckeWeil.Money.payRight 17724 q623 _ q610 q56 (@HeckeWeil.Money.payRight 17724 q608 _ q83 q56 (@HeckeWeil.Money.payLeaf 17724 17724 q56)))
   have q656 := HeckeWeil.Money.payLeft _ _ _ q648 _ (HeckeWeil.Money.payLeaf 0 17724 q365)
   let q657 := HeckeWeil.Money.scale 35448 q56
   let q658 := q610 + (q83 + q657)
   let q659 := q643 + q658
   have q660 := HeckeWeil.Money.payRight _ _ _ q659 _ (HeckeWeil.Money.payRight _ _ _ q646 _ q656)
   let q661 := q482 + q648
   have q662 := HeckeWeil.Money.payLeft _ _ _ q661 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q633)
   let q663 := q423 + q616
   have q664 := HeckeWeil.Money.payLeft _ _ _ q663 _ (HeckeWeil.Money.payLeaf 0 17724 (Real.log s))
   have q665 := HeckeWeil.Money.payRight _ _ _ q659 _ (HeckeWeil.Money.payLeft _ _ _ q661 _ q664)
   have q666 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q659 _ q662) q665
   have q670 := HeckeWeil.Money.payRight _ _ _ (q615 + q663) _ (@HeckeWeil.Money.payRight 17724 _ q648 q482 q355 (@HeckeWeil.Money.payLeft 17724 q492 q619 q647 q355 (@HeckeWeil.Money.payLeaf 0 17724 q355)))
   let q671 := q492 + q647
   have q672 := HeckeWeil.Money.payLeft _ _ _ (q482 + q671) _ (HeckeWeil.Money.payRight _ _ _ q615 _ q629)
   have q673 := HeckeWeil.Money.payRight _ _ _ q659 _ (@HeckeWeil.Money.payRight 17724 _ _ q617 q365 (@HeckeWeil.Money.payLeft 17724 q482 q618 q671 q365 (HeckeWeil.Money.payLeaf 0 17724 q365)))
   have q674 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q659 _ q672) q673
   let q676 := q617 + (q618 + q671)
   have q677 := HeckeWeil.Money.payLeft _ _ _ q676 _ (@HeckeWeil.Money.payLeft 6931 _ q643 q658 _ (@HeckeWeil.Money.payLeft 6931 _ _ q642 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   let q678 := HeckeWeil.Money.scale 0 1 + q642 + q658 + q676
   have q679 := HeckeWeil.Money.payScale 1 6931 q678 (q659 + q676) 1 q677
   have q680 := HeckeWeil.Money.payLeaf 27724 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q681 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q130 _ q680)
   have q682 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q681)
   let q683 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q130)
   let q684 := q683 + q658
   have q685 := HeckeWeil.Money.payScale 1 10000 q678 (q684 + q676) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q682
   have q686 := HeckeWeil.Money.payRight _ _ _ q617 _ (@HeckeWeil.Money.payRight 691236 _ q671 q618 q72 (@HeckeWeil.Money.payRight 691236 q620 q647 q492 q72 (@HeckeWeil.Money.payLeaf 691236 691236 q72)))
   let q687 := q617 + (q618 + (q492 + q620))
   have q688 := HeckeWeil.Money.payLeft _ _ _ q687 _ (@HeckeWeil.Money.payRight 691236 q658 _ q683 q54 (@HeckeWeil.Money.payRight 691236 _ _ q610 q54 (@HeckeWeil.Money.payLeft 691236 q83 q624 q657 q54
     (HeckeWeil.Money.payLeaf 0 691236 q54))))
   have q691 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 691236 q63)
   have q692 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q691
   have q693 := HeckeWeil.Money.payLeft _ _ _ (q610 + (q624 + q657)) _ q692
   have q695 := HeckeWeil.Money.payRight _ _ _ q624 _ (HeckeWeil.Money.payLeaf 17724 17724 q56)
   let q696 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q611)
   have q697 := HeckeWeil.Money.payRight _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q610 _ q695)
   have q698 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q699 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q698)
   have q700 := HeckeWeil.Money.payLeft _ _ _ q687 _ (HeckeWeil.Money.payLeft _ _ _ q625 _ q699)
   let q701 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q611) + q625
   have q702 := HeckeWeil.Money.payScale 17724 1 (q696 + q625 + q687) (q701 + q687) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q700
   have q703 := HeckeWeil.Money.payRight _ _ _ q617 _ (@HeckeWeil.Money.payRight 17724 _ _ q618 q355 (@HeckeWeil.Money.payLeft 17724 q492 q619 q620 q355 (@HeckeWeil.Money.payLeaf 0 17724 q355)))
   have q704 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q702 (HeckeWeil.Money.payRight _ _ _ q701 _ q703)
   have q706 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q707 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q706)
   have q708 := HeckeWeil.Money.payLeft _ _ _ q622 _ (HeckeWeil.Money.payLeft _ _ _ q625 _ q707)
   have q709 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q612 + q625 + q622) (q701 + q622) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q708
   have q710 := HeckeWeil.Money.payLeft _ _ _ q622 _ (@HeckeWeil.Money.payLeft 6931 _ q613 q625 _ (@HeckeWeil.Money.payLeft 6931 _ _ q612 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   have q715 := fun (q597 : q59 = HeckeWeil.Money.scale 39 q54) (q598 : q363 = -q364) (q599 : q72 = q63) (q600 : q56 = q59 + Real.log s) (q601 : q365 = q364 + Real.log s) (q602 : q355 = q366)
     (q603 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q604 : q72 ≤ q54) (q605 : 0 < q63) (q606 : q56 ≤ q356) => have q628 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q626 q627
     (HeckeWeil.Money.flipEq _ _ q597) :); have q636 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q632 _ q630) q635 (HeckeWeil.Money.weakenEq _ _ q598) :); have q645 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q640
     (HeckeWeil.Money.payRight _ _ _ q644 _ q641) (HeckeWeil.Money.flipEq _ _ q599) :); have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q651 q653) (HeckeWeil.Money.payLeft _ _ _ q650 _ q654)
     (@HeckeWeil.Money.flipEq q56 _ q600) :); have q667 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q660 q666 (HeckeWeil.Money.weakenEq _ _ q601) :); have q668 := (HeckeWeil.Money.stepLL _ _ _ q645 (HeckeWeil.Money.stepLL _ _ _ q655 q667) :);
     have q669 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q628 q636) q668 :); have q675 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q659 _ q670) q674 (HeckeWeil.Money.weakenEq _ _ q602) :);
     have q689 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q684 _ q686) q688 q604 :); have q690 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q679 q685 q603) q689 :);
     have q694 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 691236 _) (HeckeWeil.Money.payLeft _ _ _ q687 _ q693) q605 :); have q705 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q687 _ q697) q704 q606 :); have q714 := (fun (q607 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q711 := (HeckeWeil.Money.stepLT _ _ _ q705
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q709 q710 q607) :); have q712 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q675 q690) (HeckeWeil.Money.stepTT _ _ _ q694 q711) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q669 q712) :) :); (HeckeWeil.Money.refuteLt _ _ q714 :)
   have q716 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.A)
   have q717 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q718 := HeckeWeil.Money.NormLemma.qp_mul 99 0 1999 0 199999 0 rfl
   have q719 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 100 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q717 q718)
   have q720 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q53) q719
   have q721 := HeckeWeil.Money.NormLemma.tr _ _ _ q720 (HeckeWeil.Money.NormLemma.rpnat q53 199999)
   have q722 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q53 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.A))) _ q716 q721
   have q723 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) q722
   have q724 := HeckeWeil.Money.Translate.yes _ _ q723 (Param.cap_real u)
   have q725 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 200000 q158) (HeckeWeil.Money.flipEq _ _ q724)
   have q726 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q10) q725
   have q727 := HeckeWeil.Money.DB.mulPP _ _ q725 (@pos E u D s W)
   have q728 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q726 q727)
   have q729 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q730 := HeckeWeil.Money.protectCut _ q596 (HeckeWeil.Money.protectCut _ q715) (@HeckeWeil.Money.Bridge.tangent _ q63 q75 (@HeckeWeil.Money.Bridge.right q63) 128 (HeckeWeil.Money.DB.mulPP _ _ q201 q209)) q210
     (HeckeWeil.Money.DB.mulPP _ _ q201 q209) q728 (HeckeWeil.Money.DB.mulLogP _ _ q727) (HeckeWeil.Money.DB.mulLogP _ _ q160) q249 (HeckeWeil.Money.DB.rpLog _ _ _ q135 q136) (@HeckeWeil.Money.DB.logPosLe _ q62
     (@Real.exp_pos _) q208) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q729 (Real.log_inv q10) (HeckeWeil.Money.DB.powLog q53 39) HeckeWeil.Money.DB.onePos
   have q737 := fun (q52 : ¬s * Param.X u ^ 38 + q10 * q11 + 0 ≤ s * Param.X u ^ 39) => have q353 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q347 q352) q52 :);
     have q731 := (HeckeWeil.Money.protectCut _ q336 (HeckeWeil.Money.NormLemma.rr q308) (HeckeWeil.Money.refuteLe _ _ q353) (HeckeWeil.Money.protectCut _ q361 q730 q160) :); have q732 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q55) _ q313 _ (@HeckeWeil.Money.Bridge.dyadic _ q70 _ (@HeckeWeil.Money.Bridge.right q70) 1) q160 q731 :); have q733 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q298 _ q297) q304 q732 :); have q734 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q275 q283 q296) q733 :); have q735 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q250 q271) q734 :); have q736 := (HeckeWeil.Money.stepLT _ _ _ q178 (HeckeWeil.Money.stepTL _ _ _ q243 q735) :); (HeckeWeil.Money.crash _ q736 :)
   have q738 := Eq.mpr (id q50) (Eq.mpr (id q51) (byContradiction q737))
   exact @id (Clears q6 (s * Param.X u ^ 39) (hub W l S σ)) (Eq.mpr (id q7) (Clears.mono q49 q738)))

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
