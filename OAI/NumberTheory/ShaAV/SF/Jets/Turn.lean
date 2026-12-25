-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaAV.SF.Jets.Drive
public import Mathlib.Algebra.Ring.Action.ConjAct

/- Modified from ShaFiniteness.Jets.Turn; see also credits in ShaFiniteness. -/

/-!
## Twisting comparisons

Conjugation by the controlled shift is an automorphism. It doesn't
change bands or overflow. It fixes pure operators diagonal in the
grid index.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

private lemma shift_control {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
    {X : Op S K G} (hp : X.Pure)
    {a b : S ⟶ᵢ fixed G} (h : ∀ i j g, X.coeff i j g ≠ 0 → a j = b i) :
    X * Op.control a = Op.control b * X := by
  apply Op.ext
  intro i j g
  rw [Op.coeff_mul_control, Op.coeff_control_mul]
  by_cases e : a j = b i
  · rw [e]
    by_cases f : g = b i
    · simp [f]
    rw [Op.pure_iff.mp hp _ _ _ (by simpa [mul_inv_eq_one] using f),
      Op.pure_iff.mp hp _ _ _ (by simpa [inv_mul_eq_one] using Ne.symm f)]
  · have hx g : X.coeff i j g = 0 := by_contra (fun ne => e (h i j g ne))
    simp [hx]

namespace WorkshopV
variable (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena) (l : LayoutV u M)
    (S : SwitchV D.arena M) (i : u.Index) {X : D.script.R}

def turn : D.script.R ≃+* D.script.R :=
  let h := W.bend_unit l S i
  MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct
    (⟨Ring.inverse (W.bend l S i), _, Ring.inverse_mul_cancel _ h,
      Ring.mul_inverse_cancel _ h⟩ : D.script.Rˣ))

lemma turn_apply : W.turn l S i X = Ring.inverse (W.bend l S i) * X * W.bend l S i := rfl

lemma turn_raw (P a) : W.turn l S i (W.raw F i P a) = W.term F l S i P a := rfl

lemma turn_testF (t : u.Γ) :
    W.turn l S none (W.frameF J t).raw = W.testF J l (S.β none) t := by
  rw [turn_apply,bend_inv,testF,ArchKitV.torTest,Op.inflate_mul,Op.inflate_mul]; rfl

lemma turn_testO (i : Fin u.cap) (axis : Fin u.dim) :
    W.turn l S (some i) (W.frameO J i axis).raw = W.testO J l i (S.β (some i)) axis := by
  rw [turn_apply,bend_inv,testO,ArchKitV.formalTest,Op.inflate_mul,Op.inflate_mul,
    ← Op.inflate_subport,← Op.inflate_subport,both_fst]
  rfl

lemma turn_overflow (h : OverflowV W X) : OverflowV W (W.turn l S i X) := by
  intro x y g he
  rw [turn_apply, bend_inv, bend, twistV, twistV, Op.inflate_control,Op.inflate_control,
    Op.coeff_mul_control, Op.coeff_control_mul] at he
  exact h _ _ _ he

lemma turn_shift (hp : X.Pure) (f : Gate)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
         (delta% (delta% ρ.1).2) * ParamV.jScale u s i)))) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (ParamV.Grid u (ParamV.lvl u i) × Fin
        (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i)))) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) => @Eq Gate
        (@SwitchV.gatesV u M D.K (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActDataV.nf u D)) (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActDataV.gal u D)) D.arena S l i ((delta% ((delta% (delta% (delta% ρ.1).1).2).get (delta% (delta% ρ.1).2)).1))) (@HMul.hMul Gate Gate Gate _ (@SwitchV.gatesV u M D.K (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActDataV.nf u D)) (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActDataV.gal u D)) D.arena S l i ((delta% ((delta% (delta% (delta% ρ.1).1).2).get (delta% ρ.2)).1))) f)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i)))) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) (ActDataV.script D).S (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i)))) (fun ρ => (delta% (delta% ρ.1).2)) (ActDataV.script D).S (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Port (delta% ρ.2) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i)))) (HP D.S (StationV u D.n s i)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (delta% D.toSpectator.1)) (station W i)) y) x))) :
    W.turn l S i X = X * Op.gate f := by
  have hs : X * W.bend l S i = W.bend l S i * Op.gate f * X := by
    rw [bend,twistV,Op.inflate_control, ← Op.control_const,Op.control_mul]
    apply shift_control hp
    intro x y g he
    have k := h x y g he
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))))
       (y x : capture_1), SwitchV.gatesV S l i (capture_2.get y).1 = SwitchV.gatesV S l i (capture_2.get x).1 * f → ((fun c => SwitchV.gatesV S l i c.1) ∘ capture_2.get) y = (fun i_1 => ((fun c =>
       SwitchV.gatesV S l i c.1) ∘ capture_2.get) i_1 * (fun x => f) i_1) x from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := GermKit.U.standard Type
        let q9 := ParamV.lvl u i
        let q11 := ParamV.j u q4 s i
        have q12 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q11
        let q16 := q11 ^ (u.dim + 1)
        let q19 := HFin q16
        let q23 := HPadV u.dim q11
        let q26 := StationV u q4 s i
        let q32 := HP D.S q26
        let q33 := station W i
        let q37 := (ActDataV.script D).S
        have q46 := @ActDataV.nf u D
        have q47 := @ActDataV.gal u D
        let q51 := fixed Gate
        have q52 := twistV._proof_1 u q9 q11 (SwitchV.gatesV S l i)
        let q53 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ParamV.Grid u q9 × Fin (ρ.2 ^ (u.dim + 1)) × Fin ρ.2 → Gate) (fun ρ c => SwitchV.gatesV S l i c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty q11) (Arr (HCoordV u q9 q11) q51) q52
        let q54 := icomp q53 (hpGet q33)
        let q72 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q37
        let q75 := Arr q37 q51
        have q89 := fun (q80 : ShelfModel.Stage) => have q87 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q80 q37 q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q37 _ q81
          (@Transfer.Prog.models_empty q80) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q51 _ (fun i => Gate) q83 (@Transfer.tr_std q80 Type Gate) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q80 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => f) q72 q75 (fun i => ⟨PUnit.unit, q81 i⟩) q83 q85 :); (Transfer.doneBase q80 _ q86 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 1) Type) q87 :)
        have q90 := Transfer.doneClose _ _ q89
        let q91 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => f) q72 q75 q90
        let q92 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q75 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q75 q72 q54) q91
        have q118 := fun (q93 : ShelfModel.Stage) => have q116 := (fun (q94 : ShelfModel.Sample → Type) (q95 : Rep q93 q37 q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q37 _ q94
          (@Transfer.Prog.models_empty q93) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q51 _ (fun i => Gate) q96 (@Transfer.tr_std q93 Type Gate) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q97 :); have q115 := (fun (q99 : Reidx q93) (q100 : (i : ShelfModel.Sample) → q94 (q99.run i) → Gate) (q101 : Rep q99.stage q54 q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q37 _
          (fun i => q94 (q99.run i)) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx q95 q99) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q51 _ (fun i => Gate) q102 (@Transfer.tr_std q99.stage Type Gate) :);
          have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q114 := (fun (q105 : Reidx q99.stage) (q106 : (i : ShelfModel.Sample) → q94 (q99.run (q105.run i)) → Gate) (q107 : Rep q105.stage q91 q106) =>
          have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q37 _ (fun i => q94 (q99.run (q105.run i))) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx (Rep.reidx q95 q99) q105) :); have q109 := (Transfer.Prog.models_push _
          (fun ρ => ρ.2 → Gate) q75 _ q54 _ (fun i => q100 (q105.run i)) q108 (Rep.reidx q101 q105) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q75 _ q91 _ q106 q109 q107 :);
          have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q51 _ (fun i => Gate) q108 (@Transfer.tr_std q105.stage Type Gate) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :);
          have q113 := (@Transfer.Prog.fits q105.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) q92 q75 (fun i => ⟨⟨⟨PUnit.unit, q94 (q99.run
          (q105.run i))⟩, q100 (q105.run i)⟩, q106 i⟩) q110 q112 :); (Transfer.doneBase q105.stage _ q113 :) :); (Transfer.discharge _ _ q75 _ _ q104 q114 :) :); (Transfer.discharge _ _ q75 _ _ q98 q115 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 (Type 1) Type) q116 :)
        have q119 := Transfer.doneClose _ _ q118
        let q120 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) q92 q75 q119
        have q138 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u q9)) _ (fun i => ParamV.Grid u q9) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
          (ParamV.Grid u q9)) :); have q136 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))
          (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q15) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast
          (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q11) _ (fun i_1 => Fin (upDy (Nat.cast
          (q2 i_1) * ParamV.jScale u s i))) q20 (@Transfer.Prog.rep_readType q1 _ _ _ _ q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q10 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q24 :); have q134 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 D.S q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ D.S _ q5 (@Transfer.Prog.models_empty q1) q6 :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i_1 => ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q2 i_1) * ParamV.jScale u s i)) :) q8 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q27 :); have q133 := (fun (q29 : Reidx q1) (q30 : ((i_1 : ShelfModel.Sample) → Port (q5 (q29.run i_1))
          (ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s i))) :)) (q31 : Rep q29.stage q33 q30) => have q131 := (fun
          (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → q5 (q29.run (q34.run i))) (q36 : Rep q34.stage y q35) => have q129 := (fun (q38 : Reidx q34.stage) (q39 : (i : ShelfModel.Sample) → q5 (q29.run (q34.run (q38.run i))))
          (q40 : Rep q38.stage x q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q29.run (q34.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q29) q34) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ D.S _ (fun i => q5 (q29.run (q34.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q6 q29) q34) q38) :);
          have q43 := (Transfer.Prog.models_push _ ((fun ρ => Port ρ.2 (ParamV.Grid u q9 × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s i))) : ((_ : (_ : PUnit.{1}) × ℕ) × Type → Type)) :) q32 _ q33 _ (fun i => q30 (q34.run (q38.run i))) q42 (@Rep.reidx _ q32 _ q33 _ (@Rep.reidx _ q32 _ q33 q30 q31 q34) q38) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q37 _ y _ (fun i => q35 (q38.run i)) q43 (Rep.reidx q36 q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ x _ q39 q44 q40 :);
          have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => SwitchV.gatesV S l i (ρ.1.1.2.get ρ.1.2).1 = SwitchV.gatesV S l i (ρ.1.1.2.get ρ.2).1 * f) _ _ q45 :); have q128 := (fun (q49 : Reidx q38.stage)
          (q50 : ∀ (i_1 : ShelfModel.Sample), SwitchV.gatesV S l i ((q30 (q34.run (q38.run (q49.run i_1)))).get (q35 (q38.run (q49.run i_1)))).1 = SwitchV.gatesV S l i ((q30 (q34.run (q38.run (q49.run i_1)))).get (q39
          (q49.run i_1))).1 * f) => have q55 := (@Transfer.tr_std q49.stage Type (ParamV.Grid u q9) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u q9)) _ (fun i => ParamV.Grid u q9)
          (@Transfer.Prog.models_empty q49.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q34.run (q38.run (q49.run i_1))))) * ParamV.jScale u s i))
          (@Transfer.Prog.models_empty q49.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q49.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q29) q34) q38) q49))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q34.run (q38.run
          (q49.run i_1))))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q49.stage) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q57) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run (q49.run i_1))))) * ParamV.jScale u s i) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q49.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q11) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run
          (q49.run i_1))))) * ParamV.jScale u s i))) q60 (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q23 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run (q49.run i_1))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run
          (q49.run i_1))))) * ParamV.jScale u s i)) :) q56 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q29) q34) q38) q49 :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q37 _ (fun i => q5 (q29.run (q34.run (q38.run (q49.run i))))) (@Transfer.Prog.models_empty q49.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q26 _ (fun i_1 => ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run (q49.run i_1))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run
          (q49.run i_1))))) * ParamV.jScale u s i)) :) q66 q64 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q51 _ (fun i => Gate) q67 (@Transfer.tr_std q49.stage Type Gate) :); have q69 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 → ρ.2) (Arr q26 q51) _ q53 _ (fun i_1 c => SwitchV.gatesV S l i c.1) q68 (@Transfer.Prog.rep_read _ _ _ _ _ _ q52 _ q57) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q37 q26) _ q33 _
          (fun i => q30 (q34.run (q38.run (q49.run i)))) q67 (@Rep.reidx _ q32 _ q33 _ (@Rep.reidx _ q32 _ q33 _ (@Rep.reidx _ q32 _ q33 q30 q31 q34) q38) q49) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hpGet._proof_1 q37 q26 q33) _ q70 :); have q73 := (@Transfer.Prog.models_push q49.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr q37 q26) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q26 q51) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q7 q72 q26) q51) q53) (hpGet q33) ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, q5 (q29.run (q34.run (q38.run (q49.run i_1))))⟩, ParamV.Grid u q9 × Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run
          (q49.run i_1))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q34.run (q38.run (q49.run i_1))))) * ParamV.jScale u s i))⟩, Gate⟩, fun c =>
          SwitchV.gatesV S l i c.1⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2))) :) (fun i_1 => (q30 (q34.run (q38.run (q49.run i_1)))).get) q69 q71 :);
          have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 q37 q26 q51 q53 (hpGet q33)) _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q51 _ (fun i => Gate) q66
          (@Transfer.tr_std q49.stage Type Gate) :); have q77 := (@Transfer.Prog.models_push ((q49.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × Type) × Type) (((fun ρ =>
          ρ.1.2 → ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × Type → Type)) :) ((q75 : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 q72 q51) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type) × Type))) :)
          ((q54 : (Obj.El q75)) :) (((fun i => ⟨⟨PUnit.unit, q5 (q29.run (q34.run (q38.run (q49.run i))))⟩, Gate⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (((fun i_1 => (fun c => SwitchV.gatesV S l i c.1) ∘ (q30
          (q34.run (q38.run (q49.run i_1)))).get) : ((i : ShelfModel.Sample) → q5 (q29.run (q34.run (q38.run (q49.run i)))) → Gate)) :) q76 q74 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ y _ (fun i => q35 (q38.run
          (q49.run i))) q77 (Rep.reidx (Rep.reidx q36 q38) q49) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q37 q51 q54 y) _ q78 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q75 _ q120 _
          (fun i_1 i_2 => ((fun c => SwitchV.gatesV S l i c.1) ∘ (q30 (q34.run (q38.run (q49.run i_1)))).get) i_2 * f) q76 (@Transfer.Prog.rep_read _ _ _ _ q92 q75 q119 _ (@Transfer.Prog.models_push _ _ _ q75 _ q91 _ _
          (@Transfer.Prog.models_push _ _ _ q75 q72 q54 _ _ q66 q74) (@Transfer.Prog.rep_read _ _ _ _ q72 q75 q90 _ q66))) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ x _ (fun i => q39 (q49.run i)) q121
          (Rep.reidx q40 q49) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q37 q51 q120 x) _ q122 :); have q124 := (Transfer.tr_eq _ _ (ieval q54 y) (ieval q120 x) _ _ q79 q123 :); have q126 := (fun
          (q125 : ShelfModel.Sample) => q0 _ _ _ _ _ (q50 q125) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q124 q126) :) :); (Transfer.dischargeProof _ _ _ k _ q48 q128 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
          (Rep.reidx q6 q29) q34) q129 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q29) q131 :) :); (Transfer.discharge _ _ q32 _ _ q28 q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q134 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q136 :)
        exact Transfer.doneClose _ _ q138); clear x y he k; intro capture capture capture y x k)
    exact k
  rw [turn_apply, mul_assoc,hs,mul_assoc,← mul_assoc,
    Ring.inverse_mul_cancel _ (W.bend_unit ..), one_mul, (hp.commute _).eq]

lemma turn_fixed (hp : X.Pure)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      ifst (W.station i x) = ifst (W.station i y)) : W.turn l S i X = X := by
  rw [W.turn_shift l S i hp 1, Op.gate_one,mul_one]
  intro x y g he
  have k := h _ _ _ he
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))))
     (x y : capture_1), (capture_2.get x).1 = (capture_2.get y).1 → SwitchV.gatesV S l i (capture_2.get y).1 = SwitchV.gatesV S l i (capture_2.get x).1 * 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := GermKit.U.standard Type
      let q8 := D.S
      let q11 := fixed (ParamV.Grid u (ParamV.lvl u i))
      let q13 := ParamV.j u q4 s i
      have q14 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q13
      let q18 := q13 ^ (u.dim + 1)
      let q21 := HFin q18
      let q25 := HPadV u.dim q13
      let q28 := StationV u q4 s i
      let q34 := HP q8 q28
      let q35 := station W i
      let q42 := hpGet q35
      let q43 := ieval q42 x
      let q63 := ProdObj q11 q25
      let q66 := ieval q42 y
      have q77 := @ActDataV.nf u D
      have q78 := @ActDataV.gal u D
      have q93 := fun (q1 : ShelfModel.Stage) => have q10 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q11 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
        (@Transfer.Prog.models_empty q1) q10 :); have q91 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))
        (@Transfer.Prog.models_empty q1) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q17) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) q22 (@Transfer.Prog.rep_readType q1 _ _ _ _ q17) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q25 _
        (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q12 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :);
        have q89 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q8 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q28 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q9 q27 :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q29 :); have q88 := (fun (q31 : Reidx q1) (q32 : ((i_1 : ShelfModel.Sample) → Port (q5 (q31.run i_1)) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2
        (q31.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q31.run i_1)) * ParamV.jScale u s i))) :)) (q33 : Rep q31.stage q35 q32) => have q86 := (fun (q36 : Reidx q31.stage) (q37 : (i : ShelfModel.Sample) → q5
        (q31.run (q36.run i))) (q38 : Rep q36.stage x q37) => have q84 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → q5 (q31.run (q36.run (q39.run i)))) (q41 : Rep q39.stage y q40) =>
        have q44 := (@Transfer.tr_std q39.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q11 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
        (@Transfer.Prog.models_empty q39.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q31.run (q36.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q31) q36) q39) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast
        (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q39.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2 (q31.run (q36.run
        (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q39.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q48) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q39.stage) q50 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i))) q51 (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q31.run (q36.run
        (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i)) :) q45 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i =>
        q5 (q31.run (q36.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q31) q36) q39) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q28 _ (fun i_1 => ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i)) :) q55
        (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q57 := (Rep.reidx (@Rep.reidx _ q34 _ q35 q32 q33 q36) q39 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q34 _ q35 _ (fun i => q32 (q36.run
        (q39.run i))) q56 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q28 q35) _ q58 :); have q60 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr q8 q28) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q28) q42 ((fun i_1 => ⟨⟨PUnit.unit, q5 (q31.run (q36.run
        (q39.run i_1)))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q31.run (q36.run
        (q39.run i_1)))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q32 (q36.run (q39.run i_1))).get) q56 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q8 _ x _ (fun i => q37 (q39.run i)) q60 (Rep.reidx q38 q39) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q28 q42 x) _ q61 :); have q64 := (@Transfer.Prog.models_push q39.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q11) q25) q43 ((fun i_1 =>
        ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q31.run (q36.run
        (q39.run i_1)))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q32 (q36.run (q39.run i_1))).get (q37 (q39.run i_1))) q54 q62 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ifst._proof_1 q11 q25 q43) _ q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ y _ q40 q60 q41 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q28 q42 y) _ q67 :);
        have q69 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q63 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q7 Transfer.Prog.empty q11) q25) q66 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q31.run (q36.run (q39.run i_1)))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q32 (q36.run (q39.run i_1))).get (q40 i_1)) q54 q68 :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q11 q25 q66) _ q69 :); have q71 := (Transfer.tr_eq _ _ (ifst q43) (ifst q66) _ _ q65 q70 :); have q83 := (fun (q72 : Reidx q39.stage)
        (q73 : ∀ (i_1 : ShelfModel.Sample), ((q32 (q36.run (q39.run (q72.run i_1)))).get (q37 (q39.run (q72.run i_1)))).1 = ((q32 (q36.run (q39.run (q72.run i_1)))).get (q40 (q72.run i_1))).1) => have q74 := (Transfer.Prog.models_push _
        ((fun ρ => Port ρ.2 (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i))) : ((_ : (_ : PUnit.{1}) × ℕ) × Type → Type)) :) q34 _ q35 _
        (fun i => q32 (q36.run (q39.run (q72.run i)))) (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q31) q36) q39) q72)) (@Rep.reidx _ q7 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q31) q36) q39) q72)) (@Rep.reidx _ q34 _ q35 _ q57 q72) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
        ((ActDataV.script D).S) _ y _ (fun i => q40 (q72.run i)) q74 (Rep.reidx q41 q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) ((ActDataV.script D).S) _ x _ (fun i => q37 (q39.run (q72.run i))) q75 (Rep.reidx
        (Rep.reidx q38 q39) q72) :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => SwitchV.gatesV S l i (ρ.1.1.2.get ρ.1.2).1 = SwitchV.gatesV S l i (ρ.1.1.2.get ρ.2).1 * 1) _ _ q76 :); have q81 := (fun (q80 : ShelfModel.Sample) =>
        q0 _ _ _ _ _ (q73 q80) :); (Transfer.doneBase q72.stage _ (Transfer.finish _ _ q79 q81) :) :); (Transfer.dischargeProof _ _ _ k _ q71 q83 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q31) q36) q84 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q31) q86 :) :); (Transfer.discharge _ _ q34 _ _ q30 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q89 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q91 :)
      exact Transfer.doneClose _ _ q93); clear x y he k; intro capture capture capture x y k)
  rw [k, mul_one]

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
