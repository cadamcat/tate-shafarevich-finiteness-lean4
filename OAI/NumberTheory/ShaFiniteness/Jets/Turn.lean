-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp
public import OAI.NumberTheory.ShaFiniteness.Jets.Drive
public import Mathlib.Algebra.Ring.Action.ConjAct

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

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}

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

namespace Workshop
variable (W : Workshop D s) (J : ArchKit D.arena) (l : Layout u M)
    (S : Switch D.arena M) (i : u.Index) {X : D.script.R}

def turn : D.script.R ≃+* D.script.R :=
  let h := W.bend_unit l S i
  MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct
    (⟨Ring.inverse (W.bend l S i), _, Ring.inverse_mul_cancel _ h,
      Ring.mul_inverse_cancel _ h⟩ : D.script.Rˣ))

lemma turn_apply : W.turn l S i X = Ring.inverse (W.bend l S i) * X * W.bend l S i := rfl

lemma turn_raw (P a) : W.turn l S i (W.raw S i P a) = W.term l S i P a := rfl

lemma turn_testF (t : u.Γ) :
    W.turn l S none (W.frameF J t).raw = W.testF J l (S.β none) t := by
  rw [turn_apply,bend_inv,testF,ArchKit.torTest,Op.inflate_mul,Op.inflate_mul]; rfl

lemma turn_testO (i : Fin u.cap) :
    W.turn l S (some i) (W.frameO J i).raw = W.testO J l i (S.β (some i)) := by
  rw [turn_apply,bend_inv,testO,ArchKit.formalTest,Op.inflate_mul,Op.inflate_mul,
    ← Op.inflate_subport,← Op.inflate_subport,both_fst]
  rfl

lemma turn_overflow (h : Overflow W X) : Overflow W (W.turn l S i X) := by
  intro x y g he
  rw [turn_apply, bend_inv, bend, twist, twist, Op.inflate_control,Op.inflate_control,
    Op.coeff_mul_control, Op.coeff_control_mul] at he
  exact h _ _ _ he


lemma turn_shift (hp : X.Pure) (f : Gate)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast
         (delta% (delta% ρ.1).2) * Param.jScale u s i)))) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (Grid (Param.lvl u i) × Fin (upDy
        (Nat.cast (delta% (delta% ρ.1).2) * Param.jScale u s i)))) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) => @Eq Gate (@Switch.gates E u M D.K (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActData.nf E u D)) (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActData.gal E u D)) D.arena S l i ((delta% ((delta% (delta% (delta% ρ.1).1).2).get (delta% (delta% ρ.1).2)).1))) (@HMul.hMul Gate Gate Gate _ (@Switch.gates E u M D.K (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActData.nf E u D)) (by
          (set_option backward.isDefEq.respectTransparency false in
           exact @ActData.gal E u D)) D.arena S l i ((delta% ((delta% (delta% (delta% ρ.1).1).2).get (delta% ρ.2)).1))) f)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * Param.jScale u s i)))) × (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) (ActData.script D).S (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Port (delta% ρ.2) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * Param.jScale u s i)))) (fun ρ => (delta% (delta% ρ.1).2)) (ActData.script D).S (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Port (delta% ρ.2) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * Param.jScale u s i)))) (HP D.S (Station u D.n s i)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (delta% D.toSpectator.1)) (station W i)) y) x))) :
    W.turn l S i X = X * Op.gate f := by
  have hs : X * W.bend l S i = W.bend l S i * Op.gate f * X := by
    rw [bend,twist,Op.inflate_control, ← Op.control_const,Op.control_mul]
    apply shift_control hp
    intro x y g he
    have k := h x y g he
    (suffices q0 : ∀ (capture : ℕ), ∀ (x20 : Type), ∀ (x21 : Port x20 (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i)))), ∀ (x22 : x20), ∀ (x23 : x20), (Switch.gates S l i (x21.get x22).1 = Switch.gates S l i
       (x21.get x23).1 * f) → @Eq Gate (((fun c => Switch.gates S l i c.1) ∘ x21.get) x22) ((fun (i_1 : x20) => @HMul.hMul Gate Gate Gate (@instHMul Gate (@MulOne.toMul Gate (@MulOneClass.toMulOne Gate (@Monoid.toMulOneClass Gate
       (@DivInvMonoid.toMonoid Gate (@Group.toDivInvMonoid Gate Gate.instGroup)))))) (@Function.comp x20 (Prod (Grid (Param.lvl u i)) (Fin (upDy (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
       (@Nat.cast Real Real.instNatCast capture) (Param.jScale u s i))))) Gate (fun (c : Prod (Grid (Param.lvl u i)) (Fin (upDy (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast capture)
       (Param.jScale u s i))))) => @Switch.gates E u M (@ActData.K E u D) (@ActData.nf E u D) (@ActData.gal E u D) (@ActData.arena E u D) S l i (@Prod.fst (Grid (Param.lvl u i)) (Fin (upDy (@HMul.hMul Real Real Real
       (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast capture) (Param.jScale u s i)))) c)) (@Port.get x20 (Prod (Grid (Param.lvl u i)) (Fin (upDy (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
       (@Nat.cast Real Real.instNatCast capture) (Param.jScale u s i))))) x21) i_1) ((fun (x : x20) => f) i_1)) x23) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := GermKit.U.standard Type
        let q9 := Param.lvl u i
        let q13 := Param.j u q4 s i
        let q18 := Station u q4 s i
        let q24 := HP D.S q18
        let q25 := station W i
        let q29 := (ActData.script D).S
        have q38 := @ActData.nf E u D
        have q39 := @ActData.gal E u D
        let q43 := fixed Gate
        have q44 := twist._proof_1 q9 q13 (Switch.gates S l i)
        let q45 := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid q9 × Fin ρ.2 → Gate) (fun ρ c => Switch.gates S l i c.1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q13) (Arr (HCoord q9 q13) q43) q44
        let q46 := icomp q45 (hpGet q25)
        let q59 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q29
        let q62 := Arr q29 q43
        have q76 := fun (q67 : ShelfModel.Stage) => have q74 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q67 q29 q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _ q68
          (@Transfer.Prog.models_empty q67) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q43 _ (fun i => Gate) q70 (@Transfer.tr_std q67 Type Gate) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q67 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => f) q59 q62 (fun i => ⟨PUnit.unit, q68 i⟩) q70 q72 :); (Transfer.doneBase q67 _ q73 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 1) Type) q74 :)
        have q77 := Transfer.doneClose _ _ q76
        let q78 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => f) q59 q62 q77
        let q79 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) (fun ρ => ρ.1.2 → Gate) q62 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) q62 q59 q46) q78
        have q105 := fun (q80 : ShelfModel.Stage) => have q103 := (fun (q81 : ShelfModel.Sample → Type) (q82 : Rep q80 q29 q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _ q81
          (@Transfer.Prog.models_empty q80) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q43 _ (fun i => Gate) q83 (@Transfer.tr_std q80 Type Gate) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q84 :); have q102 := (fun (q86 : Reidx q80) (q87 : (i : ShelfModel.Sample) → q81 (q86.run i) → Gate) (q88 : Rep q86.stage q46 q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _ (fun i =>
          q81 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q82 q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q43 _ (fun i => Gate) q89 (@Transfer.tr_std q86.stage Type Gate) :);
          have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q90 :); have q101 := (fun (q92 : Reidx q86.stage) (q93 : (i : ShelfModel.Sample) → q81 (q86.run (q92.run i)) → Gate) (q94 : Rep q92.stage q78 q93) =>
          have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _ (fun i => q81 (q86.run (q92.run i))) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx (Rep.reidx q82 q86) q92) :); have q96 := (Transfer.Prog.models_push _
          (fun ρ => ρ.2 → Gate) q62 _ q46 _ (fun i => q87 (q92.run i)) q95 (Rep.reidx q88 q92) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q62 _ q78 _ q93 q96 q94 :); have q98 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ q43 _ (fun i => Gate) q95 (@Transfer.tr_std q92.stage Type Gate) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q98 :); have q100 := (@Transfer.Prog.fits q92.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) q79 q62 (fun i => ⟨⟨⟨PUnit.unit, q81 (q86.run (q92.run i))⟩, q87 (q92.run i)⟩, q93 i⟩) q97 q99 :);
          (Transfer.doneBase q92.stage _ q100 :) :); (Transfer.discharge _ _ q62 _ _ q91 q101 :) :); (Transfer.discharge _ _ q62 _ _ q85 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 1) Type) q103 :)
        have q106 := Transfer.doneClose _ _ q105
        let q107 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Gate)) × (ρ.1.2 → Gate)) (fun ρ => ρ.1.1.2 → Gate) (fun ρ i => ρ.1.2 i * ρ.2 i) q79 q62 q106
        have q125 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (Grid q9)) _ (fun i => Grid q9) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid q9)) :);
          have q123 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 (Param.jScale u s i)) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q12 :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q10 q15 :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q121 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 D.S q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ D.S _ q5
          (@Transfer.Prog.models_empty q1) q6 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i_1 => Grid q9 × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q8 q17 :);
          have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q19 :); have q120 := (fun (q21 : Reidx q1) (q22 : (i_1 : ShelfModel.Sample) → Port (q5 (q21.run i_1)) (Grid q9 × Fin (upDy (Nat.cast (q2
          (q21.run i_1)) * Param.jScale u s i)))) (q23 : Rep q21.stage q25 q22) => have q118 := (fun (q26 : Reidx q21.stage) (q27 : (i : ShelfModel.Sample) → q5 (q21.run (q26.run i))) (q28 : Rep q26.stage y q27) => have q116 := (fun
          (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → q5 (q21.run (q26.run (q30.run i)))) (q32 : Rep q30.stage x q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q21.run (q26.run
          (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q21) q26) q30) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ D.S _ (fun i => q5 (q21.run (q26.run (q30.run i)))) q33
          (Rep.reidx (Rep.reidx (Rep.reidx q6 q21) q26) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Grid q9 × Fin (upDy (Nat.cast ρ.1.2 * Param.jScale u s i)))) q24 _ q25 _ (fun i => q22 (q26.run (q30.run i))) q34
          (@Rep.reidx _ q24 _ q25 _ (@Rep.reidx _ q24 _ q25 q22 q23 q26) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q29 _ y _ (fun i => q27 (q30.run i)) q35 (Rep.reidx q28 q30) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ x _ q31 q36 q32 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.gates S l i (ρ.1.1.2.get ρ.1.2).1 = Switch.gates S l i
          (ρ.1.1.2.get ρ.2).1 * f) _ _ q37 :); have q115 := (fun (q41 : Reidx q30.stage) (q42 : ∀ (i_1 : ShelfModel.Sample), Switch.gates S l i ((q22 (q26.run (q30.run (q41.run i_1)))).get (q27 (q30.run
          (q41.run i_1)))).1 = Switch.gates S l i ((q22 (q26.run (q30.run (q41.run i_1)))).get (q31 (q41.run i_1))).1 * f) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (Grid q9)) _ (fun i => Grid q9)
          (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type (Grid q9)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2 (q21.run (q26.run (q30.run
          (q41.run i_1))))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q21) q26) q30) q41))) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q21.run (q26.run (q30.run (q41.run i_1))))) * Param.jScale u s i))) q47 q49 :);
          have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q21) q26) q30) q41 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _
          (fun i => q5 (q21.run (q26.run (q30.run (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i_1 => Grid q9 × Fin (upDy (Nat.cast (q2 (q21.run
          (q26.run (q30.run (q41.run i_1))))) * Param.jScale u s i))) q53 q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q43 _ (fun i => Gate) q54 (@Transfer.tr_std q41.stage Type Gate) :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q18 q43) _ q45 _ (fun i_1 c => Switch.gates S l i c.1) q55 (@Transfer.Prog.rep_read _ _ _ _ _ _ q44 _ q48) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
          Port ρ.1.2 ρ.2) (HP q29 q18) _ q25 _ (fun i => q22 (q26.run (q30.run (q41.run i)))) q54 (@Rep.reidx _ q24 _ q25 _ (@Rep.reidx _ q24 _ q25 _ (@Rep.reidx _ q24 _ q25 q22 q23 q26) q30) q41) :);
          have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q29 q18 q25) _ q57 :); have q60 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
          ρ.1.1.1.2 → ρ.1.1.2) (Arr q29 q18) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q18 q43) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 q59 q18) q43) q45) (hpGet q25) (fun i_1 => ⟨⟨⟨⟨PUnit.unit, q5 (q21.run (q26.run (q30.run (q41.run i_1))))⟩, Grid q9 × Fin (upDy (Nat.cast (q2 (q21.run (q26.run
          (q30.run (q41.run i_1))))) * Param.jScale u s i))⟩, Gate⟩, fun c => Switch.gates S l i c.1⟩) (fun i_1 => (q22 (q26.run (q30.run (q41.run i_1)))).get) q56 q58 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
          (@icomp._proof_1 q29 q18 q43 q45 (hpGet q25)) _ q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q43 _ (fun i => Gate) q53 (@Transfer.tr_std q41.stage Type Gate) :); have q64 := (@Transfer.Prog.models_push
          ((q41.stage : ShelfModel.Stage) :) ((_ : (_ : PUnit.{1}) × Type) × Type) (((fun ρ => ρ.1.2 → ρ.2) : ((_ : (_ : PUnit.{1}) × Type) × Type → Type)) :) ((q62 : Obj) :) (((Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q7 q59 q43) : (Transfer.Prog.Env ((_ : (_ : PUnit.{1}) × Type) × Type))) :) ((q46 : (Obj.El q62)) :) (((fun i => ⟨⟨PUnit.unit, q5 (q21.run (q26.run (q30.run
          (q41.run i))))⟩, Gate⟩) : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (((fun i_1 => (fun c => Switch.gates S l i c.1) ∘ (q22 (q26.run (q30.run (q41.run i_1)))).get) : ((i : ShelfModel.Sample) → q5 (q21.run
          (q26.run (q30.run (q41.run i)))) → Gate)) :) q63 q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ y _ (fun i => q27 (q30.run (q41.run i))) q64 (Rep.reidx (Rep.reidx q28 q30) q41) :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q43 q46 y) _ q65 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q62 _ q107 _ (fun i_1 i_2 => ((fun c => Switch.gates S l i c.1) ∘ (q22
          (q26.run (q30.run (q41.run i_1)))).get) i_2 * f) q63 (@Transfer.Prog.rep_read _ _ _ _ q79 q62 q106 _ (@Transfer.Prog.models_push _ _ _ q62 _ q78 _ _ (@Transfer.Prog.models_push _ _ _ q62 q59 q46 _ _ q53 q61)
          (@Transfer.Prog.rep_read _ _ _ _ q59 q62 q77 _ q53))) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ x _ (fun i => q31 (q41.run i)) q108 (Rep.reidx q32 q41) :);
          have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 q43 q107 x) _ q109 :); have q111 := (Transfer.tr_eq _ _ (ieval q46 y) (ieval q107 x) _ _ q66 q110 :); have q113 := (fun (q112 : ShelfModel.Sample) => q0 _ _ _ _ _
          (q42 q112) :); (Transfer.doneBase q41.stage _ (Transfer.finish _ _ q111 q113) :) :); (Transfer.dischargeProof _ _ _ k _ q40 q115 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q21) q26) q116 :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q21) q118 :) :); (Transfer.discharge _ _ q24 _ _ q20 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q123 :)
        exact Transfer.doneClose _ _ q125); clear x y he k; intro capture capture capture y x k)
    exact k
  rw [turn_apply, mul_assoc,hs,mul_assoc,← mul_assoc,
    Ring.inverse_mul_cancel _ (W.bend_unit ..), one_mul, (hp.commute _).eq]

lemma turn_fixed (hp : X.Pure)
    (h : ∀ x y g, X.coeff x y g ≠ 0 →
      ifst (W.station i x) = ifst (W.station i y)) : W.turn l S i X = X := by
  rw [W.turn_shift l S i hp 1, Op.gate_one,mul_one]
  intro x y g he
  have k := h _ _ _ he
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Port capture_1 (Grid (Param.lvl u i) × Fin (upDy (Nat.cast capture * Param.jScale u s i)))) (x y : capture_1), (capture_2.get x).1 = (capture_2.get y).1 → Switch.gates S l i
     (capture_2.get y).1 = Switch.gates S l i (capture_2.get x).1 * 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := D.S
      let q9 := fixed (Grid (Param.lvl u i))
      let q13 := Param.j u q4 s i
      let q16 := HFin q13
      let q19 := Station u q4 s i
      let q25 := HP q7 q19
      let q26 := station W i
      let q33 := hpGet q26
      let q34 := ieval q33 x
      let q50 := ProdObj q9 q16
      let q53 := ieval q33 y
      have q68 := @ActData.nf E u D
      have q69 := @ActData.gal E u D
      have q84 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid
        (Param.lvl u i))) :); have q82 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i))
        (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i_1 => Fin (upDy
        (Nat.cast (q2 i_1) * Param.jScale u s i))) q10 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q80 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q19 _
        (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q8 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q20 :); have q79 := (fun (q22 : Reidx q1)
        (q23 : (i_1 : ShelfModel.Sample) → Port (q5 (q22.run i_1)) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q22.run i_1)) * Param.jScale u s i)))) (q24 : Rep q22.stage q26 q23) => have q77 := (fun (q27 : Reidx q22.stage)
        (q28 : (i : ShelfModel.Sample) → q5 (q22.run (q27.run i))) (q29 : Rep q27.stage x q28) => have q75 := (fun (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → q5 (q22.run (q27.run (q30.run i)))) (q32 : Rep q30.stage y q31) =>
        have q35 := (@Transfer.tr_std q30.stage Type (Grid (Param.lvl u i)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i_1 => Grid (Param.lvl u i))
        (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q22.run (q27.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q22) q27) q30) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (Param.jScale u s i)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2
        (q22.run (q27.run (q30.run i_1)))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q30.stage) q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q16 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q22.run (q27.run (q30.run i_1)))) * Param.jScale u s i))) q36 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q7 _ (fun i => q5 (q22.run (q27.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q22) q27) q30) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q19 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q22.run (q27.run (q30.run i_1)))) * Param.jScale u s i))) q42 (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q44 := (Rep.reidx
        (@Rep.reidx _ q25 _ q26 q23 q24 q27) q30 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q25 _ q26 _ (fun i => q23 (q27.run (q30.run i))) q43 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q7 q19 q26) _ q45 :); have q47 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q7 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q7) q19) q33 (fun i_1 => ⟨⟨PUnit.unit, q5 (q22.run (q27.run (q30.run i_1)))⟩, Grid (Param.lvl u i) × Fin (upDy
        (Nat.cast (q2 (q22.run (q27.run (q30.run i_1)))) * Param.jScale u s i))⟩) (fun i_1 => (q23 (q27.run (q30.run i_1))).get) q43 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ x _ (fun i => q28 (q30.run i)) q47
        (Rep.reidx q29 q30) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q19 q33 x) _ q48 :); have q51 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q50
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q9) q16) q34 (fun i_1 => ⟨⟨PUnit.unit, Grid
        (Param.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q22.run (q27.run (q30.run i_1)))) * Param.jScale u s i))⟩) (fun i_1 => (q23 (q27.run (q30.run i_1))).get (q28 (q30.run i_1))) q41 q49 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ifst._proof_1 q9 q16 q34) _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ y _ q31 q47 q32 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 q19 q33 y) _ q54 :);
        have q56 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q9) q16) q53 (fun i_1 => ⟨⟨PUnit.unit, Grid (Param.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q22.run (q27.run
        (q30.run i_1)))) * Param.jScale u s i))⟩) (fun i_1 => (q23 (q27.run (q30.run i_1))).get (q31 i_1)) q41 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q9 q16 q53) _ q56 :); have q58 := (Transfer.tr_eq _ _
        (ifst q34) (ifst q53) _ _ q52 q57 :); have q74 := (fun (q59 : Reidx q30.stage) (q60 : ∀ (i_1 : ShelfModel.Sample), ((q23 (q27.run (q30.run (q59.run i_1)))).get (q28 (q30.run (q59.run i_1)))).1 = ((q23 (q27.run (q30.run
        (q59.run i_1)))).get (q31 (q59.run i_1))).1) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q22) q27) q30) q59 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q22) q27) q30) q59 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q22.run (q27.run (q30.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q5 (q22.run (q27.run (q30.run (q59.run i))))) q63 q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.2 (Grid (Param.lvl u i) × Fin (upDy
        (Nat.cast ρ.1.2 * Param.jScale u s i)))) q25 _ q26 _ (fun i => q23 (q27.run (q30.run (q59.run i)))) q64 (Rep.reidx q44 q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) ((ActData.script D).S) _ y _ (fun i => q31
        (q59.run i)) q65 (Rep.reidx q32 q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) ((ActData.script D).S) _ x _ (fun i => q28 (q30.run (q59.run i))) q66 (Rep.reidx (Rep.reidx q29 q30) q59) :);
        have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => Switch.gates S l i (ρ.1.1.2.get ρ.1.2).1 = Switch.gates S l i (ρ.1.1.2.get ρ.2).1 * 1) _ _ q67 :); have q72 := (fun (q71 : ShelfModel.Sample) => q0 _ _ _ _ _ (q60 q71) :);
        (Transfer.doneBase q59.stage _ (Transfer.finish _ _ q70 q72) :) :); (Transfer.dischargeProof _ _ _ k _ q58 q74 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q22) q27) q75 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx q6 q22) q77 :) :); (Transfer.discharge _ _ q25 _ _ q21 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q82 :)
      exact Transfer.doneClose _ _ q84); clear x y he k; intro capture capture capture x y k)
  rw [k, mul_one]

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
