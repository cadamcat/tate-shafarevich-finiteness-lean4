-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Dense
open Growth

private def trajectory {X S : Type} (next : X → S → X) (x : X)
    {n : ℕ} (s : Fin n → S) : ℕ → X
  | 0 => x
  | i+1 =>
    if h : i < n then next (trajectory next x s i) (s ⟨i,h⟩) else x

private lemma change {X S : Type} (next : X → S → X) (x : X)
    {n : ℕ} (s : Fin n → S) (i : ℕ) (hi : i < n) (a : S) :
    ∃ s' : Fin n → S,
      trajectory next x s' (i+1) = next (trajectory next x s i) a := by
  let s' := Function.update s ⟨i,hi⟩ a
  have agree {j} (hj : j ≤ i) : trajectory next x s' j = trajectory next x s j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h : j < n := by omega
      have e : s' ⟨j,h⟩ = s ⟨j,h⟩ := Function.update_of_ne (by simp; omega) ..
      rw [trajectory, dif_pos h, ih (by omega),e]
      symm; rw [trajectory,dif_pos h]
  exact ⟨s',by rw [trajectory,dif_pos hi,agree]; simp [s']; rfl⟩

variable {G : Scale} {X S : Obj.{0}}

private def walk (next : Arr X (Arr S X)) (x : X)
    {n : ℕˢ} (s : HFin n ⟶ᵢ S) (j : ℕˢ) : X :=
  Transfer.Prog.read ((_ : (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2)) × ℕ) × (Fin
    (delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ℕ) (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (fun ρ => trajectory (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2)) × ℕ) × (Fin
    (delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2)) × ℕ) (fun ρ => Fin
    (delta% ρ.2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Arr (HFin n) S) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → (delta% (delta% ρ.1).2))) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((delta% (delta% ρ.1).2) → (delta% ρ.2) → (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2)) X (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
    (delta% (delta% ρ.1).2) → (delta% ρ.2) → (delta% (delta% ρ.1).2)) (Arr X (Arr S X)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty X) S) next) x) n) s) j) X (by
      (set_option backward.isDefEq.respectTransparency false in
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 X q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ X _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ X _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr S X) _ (fun i => q4 i → q2 i) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q46 := (fun
         (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → q4 (q12.run i) → q2 (q12.run i)) (q14 : Rep q12.stage next q13) => have q44 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q2 (q12.run
         (q15.run i))) (q17 : Rep q15.stage x q16) => have q42 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q15.stage n q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q18
         (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin
         (q18 i)) (@Transfer.Prog.models_empty q15.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q12.run (q15.run i))) q22 (Rep.reidx (Rep.reidx q5 q12) q15) :);
         have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q40 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → Fin (q18 (q25.run i)) → q4 (q12.run (q15.run (q25.run i))))
         (q27 : Rep q25.stage s q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ X _ (fun i => q2 (q12.run (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q12) q15) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q12.run (q15.run (q25.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q15) q25) :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) (Arr X (Arr S X)) _ next _ (fun i => q13 (q15.run (q25.run i))) q31 (@Rep.reidx _ _ _ next _ (@Rep.reidx _ _ _ next q13 q14 q15) q25) :);
         have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ x _ (fun i => q16 (q25.run i)) q32 (Rep.reidx q17 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q18 (q25.run i)) q33
         (Rep.reidx q19 q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.1.2) (Arr (HFin n) S) _ s _ q26 q34 q27 :); have q38 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q25.stage j q28) =>
         have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q28 q35 q29 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ => trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ X _ q36 (Rep.reidx
         (Rep.reidx (Rep.reidx q3 q12) q15) q25) :); (Transfer.doneBase q25.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q38 :) :); (Transfer.discharge _ _ (Arr (HFin n) S) _ _ q24 q40 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q42 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q12) q44 :) :); (Transfer.discharge _ _ (Arr X (Arr S X)) _ _ q11 q46 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
       exact Transfer.doneClose _ _ q52))

/-- Contradict positive merit at x by always advancing the merit strictly
while a step budget decreases strictly. -/
lemma descend (n : ℕˢ) [Testable (HFin (n+1))] [Testable (HFin n ⟶ᵢ S)] [e : Nonempty S]
    (next : Arr X (Arr S X)) (grade : X → ℕˢ) (ok : X → Prop)
    (merit : ∀ x : X, ok x → G.R)
    (step : ∀ y hy, 0 < merit y hy →
      ∃ s, ∃ hy', grade (next y s) < grade y ∧ merit y hy < merit (next y s) hy')
    (x : X) (hx : ok x) (gn : grade x ≤ n)
    (lg : Legal grade) (lo : Legal ok) (lm : Legal merit) :
    merit x hx ≤ 0 := by
  classical
  by_contra! mx
  let I := HFin (n+1) ×ᵢ (HFin n ⟶ᵢ S)
  let w (p : I) := walk next x (isnd p) (hval (ifst p))
  let f (p : I) :=
    if h : ok (w p) ∧ grade (w p) + hval (ifst p) ≤ n then merit (w p) h.1 else 0
  obtain ⟨r,rz,wr⟩ : ∃ p : I, hval (ifst p) = 0 ∧ w p = x := by
    unfold w
    (suffices q0 : ∀ {x23 : Type}, ∀ [x24 : Nonempty x23], ∀ (x25 : ℕ), ∀ {x26 : Type}, ∀ (x27 : x26 → x23 → x26), ∀ (x28 : x26), @Exists (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x25 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25 → x23)) (fun
       (p : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x25 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25 → x23)) => @And (@Eq ℕ p.1.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (trajectory x27 x28 p.2 p.1.val = x28)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q20 := Arr X (Arr S X)
        let q27 := n + 1
        let q30 := HFin q27
        let q35 := Arr (HFin n) S
        have q136 := fun (q1 : ShelfModel.Stage) => have q134 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q132 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q130 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage n q7) =>
          have q128 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q5.stage X q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ q9 (@Transfer.Prog.models_empty q5.stage) q10 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (Arr S X) _ (fun i => q2 (q5.run i) → q9 i) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q127 := (fun (q17 : Reidx q5.stage) (q18 : (i : ShelfModel.Sample) → q9 (q17.run i) → q2
          (q5.run (q17.run i)) → q9 (q17.run i)) (q19 : Rep q17.stage next q18) => have q125 := (fun (q21 : Reidx q17.stage) (q22 : (i : ShelfModel.Sample) → q9 (q17.run (q21.run i))) (q23 : Rep q21.stage x q22) =>
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q17.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q8 q17) q21) :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q21.stage ℕ 1) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q27 _ (fun i => q7 (q17.run (q21.run i)) + 1) (@Transfer.Prog.models_empty q21.stage) q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q30 _ (fun i => Fin (q7 (q17.run (q21.run i)) + 1)) (@Transfer.Prog.models_empty q21.stage) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 (q17.run
          (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q17.run (q21.run i)))) q32 (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q17) q21) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Fin (q7 (q17.run
          (q21.run i))) → q2 (q5.run (q17.run (q21.run i)))) q31 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
          have q119 : (∀ (q38 : Obj.El I), ∀ (q39 : Reidx q21.stage), ∀ (q40 : (i : ShelfModel.Sample) → Fin (q7 (q17.run (q21.run (q39.run i))) + 1) × (Fin (q7 (q17.run (q21.run (q39.run i)))) → q2 (q5.run (q17.run (q21.run
            (q39.run i)))))), (Rep q39.stage q38 q40) → @Transfer.Tr q39.stage (hval (ifst q38) = std 0 ∧ walk next x (isnd q38) (hval (ifst q38)) = x) (fun (i : ShelfModel.Sample) => @And (@Eq ℕ (@Fin.val ((@Sigma.mk (@Sigma PUnit.{1} fun
            (x : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Nat) => Fin (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Nat) ρ)) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Nat) PUnit.unit (@HAdd.hAdd Nat Nat Nat
            (@instHAdd Nat instAddNat) (q7 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q17) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q17) q21) q39 i)))) (@OfNat.ofNat Nat
            (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q7 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q17) q21 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q17) q21) q39 i)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q7 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q5) q17) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q17) q21) q39 i)))) → q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q17) q21
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q17) q21) q39 i))))) (q40 i))).1.2) ((@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Nat) => Fin
            (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Nat) ρ)) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Nat) PUnit.unit (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q7 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q5) q17) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q17) q21) q39 i)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat
            (@instHAdd Nat instAddNat) (q7 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q17) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q17) q21) q39 i)))) (@OfNat.ofNat Nat
            (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q7 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q17) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q17) q21) q39 i)))) → q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q17 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q17) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q5) q17) q21) q39 i))))) (q40 i))).2)) 0) (@Eq (@Sigma.snd Unit (fun ρ => Type) (@Sigma.fst ((_ : Unit) × Type) (fun ρ => Type) (@Sigma.fst ((_ : (_ : Unit) × Type) × Type) (fun ρ =>
            ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst
            ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
            (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
            (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩))))))))
            (@trajectory (@Sigma.snd Unit (fun ρ => Type) (@Sigma.fst ((_ : Unit) × Type) (fun ρ => Type) (@Sigma.fst ((_ : (_ : Unit) × Type) × Type) (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst
            ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ)
            (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
            ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run
            (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩)))))))) (@Sigma.snd ((_ : Unit) × Type) (fun ρ => Type) (@Sigma.fst
            ((_ : (_ : Unit) × Type) × Type) (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst
            ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
            (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
            (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩)))))))
            (@Sigma.snd ((_ : (_ : Unit) × Type) × Type) (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst
            ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
            (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
            (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩))))))
            (@Sigma.snd ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ =>
            ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
            ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run
            (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩))))) (@Sigma.snd
            ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
            (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
            (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩)))) (@Sigma.snd
            ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
            ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run
            (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩))) (@Sigma.snd
            ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run
            (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run (q21.run (q39.run i)))⟩, (q40 i).2⟩, (q40 i).1.val⟩))) (q22 (q39.run i))))) := (fun (q38 : Obj.El I) (q39 : Reidx q21.stage)
          (q40 : (i : ShelfModel.Sample) → Fin (q7 (q17.run (q21.run (q39.run i))) + 1) × (Fin (q7 (q17.run (q21.run (q39.run i)))) → q2 (q5.run (q17.run (q21.run (q39.run i)))))) (q41 : Rep q39.stage q38 q40) =>
          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q39.stage)
          (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q8 q17) q21) q39)) (@Transfer.tr_std _ ℕ _)) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => q7 (q17.run (q21.run (q39.run i))) + 1)
          (@Transfer.Prog.models_empty q39.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q7 (q17.run (q21.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx q8 q17) q21) q39))) :); have q45 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q17) q21) q39 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q17.run (q21.run (q39.run i))))) q44 q45 :);
          have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q30 _ (fun i => Fin (q7 (q17.run (q21.run (q39.run i))) + 1))
          (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q35 _ (fun i => Fin (q7 (q17.run (q21.run (q39.run i)))) → q2 (q5.run (q17.run
          (q21.run (q39.run i))))) q48 q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q30 q35) _ q38 _ q40 q49 q41 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q30 q35 q38) _ q50 :);
          have q52 := (@Transfer.Prog.models_push q39.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q30 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q27) (ifst q38) (fun i => ⟨PUnit.unit, q7 (q17.run (q21.run
          (q39.run i))) + 1⟩) (fun i => (q40 i).1) q43 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q27 (ifst q38)) _ q52 :); let q54 := (hval (ifst q38) :); have q55 := (Transfer.tr_eq _ _ q54 _ _ _ q53
          (@Transfer.tr_std q39.stage ℕ 0) :); have q107 := (fun (q56 : ShelfModel.Stage) => have q105 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q56 X q57) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ q57
          (@Transfer.Prog.models_empty q56) q58 :); have q103 := (fun (q59 : ShelfModel.Sample → Type) (q60 : Rep q56 S q59) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q59 (@Transfer.Prog.models_empty q56) q60 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ q57 q62 q58 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (Arr S X) _ (fun i => q59 i → q57 i) q61 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q102 := (fun (q67 : Reidx q56) (q68 : (i : ShelfModel.Sample) → q57 (q67.run i) → q59
          (q67.run i) → q57 (q67.run i)) (q69 : Rep q67.stage next q68) => have q100 := (fun (q70 : Reidx q67.stage) (q71 : (i : ShelfModel.Sample) → q57 (q67.run (q70.run i))) (q72 : Rep q70.stage x q71) => have q98 := (fun
          (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q70.stage n q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q73 (@Transfer.Prog.models_empty q70.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q73 i)) (@Transfer.Prog.models_empty q70.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ S _ (fun i => q59 (q67.run (q70.run i))) q77 (Rep.reidx (Rep.reidx q60 q67) q70) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q97 := (fun (q80 : Reidx q70.stage)
          (q81 : (i : ShelfModel.Sample) → Fin (q73 (q80.run i)) → q59 (q67.run (q70.run (q80.run i)))) (q82 : Rep q80.stage (isnd q38) q81) => have q85 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q67) q70) q80 :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q57 (q67.run (q70.run (q80.run i)))) (@Transfer.Prog.models_empty q80.stage) q85 :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q60 q67) q70) q80 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q59 (q67.run (q70.run (q80.run i)))) q86 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q20 _ next _ (fun i => q68
          (q70.run (q80.run i))) q88 (@Rep.reidx _ q20 _ next _ (@Rep.reidx _ q20 _ next q68 q69 q70) q80) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ x _ (fun i => q71 (q80.run i)) q89 (Rep.reidx q72 q80) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q73 (q80.run i)) q90 (Rep.reidx q74 q80) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.1.2) q35 _
          (isnd q38) _ q81 q91 q82 :); have q95 := (fun (q83 : ShelfModel.Sample → ℕ) (q84 : Rep q80.stage q54 q83) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ q83 q92 q84 :); have q94 := (Transfer.Prog.fits _
          (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ => trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ X _ q93 q85 :); (Transfer.doneBase q80.stage _ q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80.stage Type ℕ) q95 :) :);
          (Transfer.discharge _ _ q35 _ _ q79 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70.stage Type ℕ) q98 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q58 q67) q100 :) :);
          (Transfer.discharge _ _ q20 _ _ q66 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q105 :) :);
          have q108 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q17) q21) q39 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q9 (q17.run (q21.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q17.run (q21.run (q39.run i))))) q109 q45 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q20 _ next _ (fun i =>
          q18 (q21.run (q39.run i))) q110 (@Rep.reidx _ q20 _ next _ (@Rep.reidx _ q20 _ next q18 q19 q21) q39) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ x _ (fun i => q22 (q39.run i)) q111 (Rep.reidx q23 q39) :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q7 (q17.run (q21.run (q39.run i)))) q112 (Rep.reidx (Rep.reidx (Rep.reidx q8 q17) q21) q39) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
          (@isnd._proof_1 q30 q35 q38) _ q50 :); have q115 := (@Transfer.Prog.models_push q39.stage ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.1.2) q35
          (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) (fun ρ =>
          ρ.1.1.2) X (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty X) S) next) x) n) (isnd q38) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q9 (q17.run (q21.run (q39.run i)))⟩, q2 (q5.run (q17.run (q21.run (q39.run i))))⟩, q18 (q21.run (q39.run i))⟩, q22 (q39.run i)⟩, q7 (q17.run
          (q21.run (q39.run i)))⟩) (fun i => (q40 i).2) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ (fun i => (q40 i).1.val) q115 q53 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q107) _ q116 :); have q118 := (Transfer.tr_eq _ _ (walk next x (isnd q38) q54) _ _ _ q117 (Rep.reidx q23 q39) :); (Transfer.tr_and _ _ _ _ q55 q118 :) :); have q120 := (@Transfer.tr_ex q21.stage I (fun i =>
          Fin (q7 (q17.run (q21.run i)) + 1) × (Fin (q7 (q17.run (q21.run i))) → q2 (q5.run (q17.run (q21.run i))))) (fun p => hval (ifst p) = 0 ∧ walk next x (isnd p) (hval (ifst p)) = x) (fun i p => p.1.val = 0 ∧ trajectory (q18
          (q21.run i)) (q22 i) p.2 p.1.val = q22 i) q37 q119 :); have q123 := (fun (q121 : ShelfModel.Sample) => @q0 _ (q6 (q17.run (q21.run q121))) (q7 (q17.run (q21.run q121))) (q9 (q17.run (q21.run q121))) (q18 (q21.run q121))
          (q22 q121) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q120 q123) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q10 q17) q125 :) :); (Transfer.discharge _ _ q20 _ _ q16 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q5.stage (Type 1) Type) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q130 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_nonempty _ _ q3) q132 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q134 :)
        exact Transfer.doneClose _ _ q136); rename_i qc1 qc0; clear X S descend n qc1 qc0 e next grade ok merit step x hx gn lg lo lm mx I w f; intro S e n X next x)
    exact ⟨(0, fun _ => e.some),rfl,rfl⟩

  have : Nonempty I := ⟨r⟩
  obtain ⟨p,hp⟩ := Legal.exists_max (f := f) (by unfold f w; exact fun I_1 => plot_fun fun J r x_1 a => plot_dite (Plot.app (Plot.app (legal_and J) (Plot.app (lo J) (Transfer.Prog.plot_read
                                                   ((_ : (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) × (Fin ρ.2 → ρ.1.1.1.2)) × ℕ) (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ =>
                                                   trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                   ((ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) × (Fin ρ.2 → ρ.1.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
                                                   ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.1.2) (legal_auto (Transfer.Prog.push
                                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) X (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2)
                                                   (X ⟶ᵢ S ⟶ᵢ X) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty X) S) next) x) n) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                                   (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J) ‹Plot x_1›))) (Transfer.Prog.plot_read
                                                   ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                   (fixed ℕ) Transfer.Prog.empty (n + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J) ‹Plot x_1›)))))))) (Transfer.Prog.plot_readProp
                                                   ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
                                                   (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Plot.app (lg J) (Transfer.Prog.plot_read
                                                   ((_ : (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) × (Fin ρ.2 → ρ.1.1.1.2)) × ℕ) (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ =>
                                                   trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                   ((ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) × (Fin ρ.2 → ρ.1.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
                                                   ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.1.2) (legal_auto (Transfer.Prog.push
                                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) X (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2)
                                                   (X ⟶ᵢ S ⟶ᵢ X) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty X) S) next) x) n) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                                   (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J) ‹Plot x_1›))) (Transfer.Prog.plot_read
                                                   ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                   (fixed ℕ) Transfer.Prog.empty (n + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J) ‹Plot x_1›)))))))) (Transfer.Prog.plot_read
                                                   ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                   (fixed ℕ) Transfer.Prog.empty (n + 1)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J) ‹Plot x_1›))))))) (legal_auto n J)))) (plot_fun
                                                   fun J_1 r x_2 a => Plot.app (Plot.app (lm J_1) (Transfer.Prog.plot_read
                                                   ((_ : (ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) × (Fin ρ.2 → ρ.1.1.1.2)) × ℕ) (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ =>
                                                   trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                   ((ρ : (_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) × (Fin ρ.2 → ρ.1.1.1.2)) (fun ρ => ℕ) (Transfer.Prog.plot_push
                                                   ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.1.2) (legal_auto (Transfer.Prog.push
                                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) X (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2)
                                                   (X ⟶ᵢ S ⟶ᵢ X) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty X) S) next) x) n) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                                                   (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app
                                                   (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                                                   (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J_1) (Transfer.Prog.plot_read
                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                   (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                   (GermKit.U.standard Type) Transfer.Prog.empty (HFin (n + 1))) (HFin n ⟶ᵢ S)) J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))))
                                                   (plot_proof fun i => (x_2 i).left)) (plot_fun fun J_1 r x_2 a => legal_auto 0 J_1))
  have pf : 0 < f p := lt_of_lt_of_le (by simpa [f,wr,rz,hx,gn] using mx) (hp r)
  unfold f at pf
  split at pf
  · rename_i okp
    obtain ⟨s,oky,lt,gt⟩ := step _ _ pf
    have hy := okp.2
    have ht : hval (ifst p) < n ∧
        grade (next (w p) s) + (hval (ifst p) + 1) ≤ n := by
      (suffices q0 : ∀ (capture : ℕ), ∀ (x38 : ℕ), ∀ {x39 : Type}, ∀ (x40 : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x38 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x38 → x39)), (capture + x40.1.val ≤ x38) → ∀ (x42 : ℕ), (x42 < capture) → @And
         (x40.1.val < x38) (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x42 (@HAdd.hAdd ℕ ℕ ℕ _ x40.1.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) x38) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q11 := n + 1
          let q14 := HFin q11
          let q20 := Arr (HFin n) S
          let q26 := hval (ifst p)
          have q27 := @instAddHy._proof_1 ℕ instAddNat (grade (w p)) q26
          let q39 := ProdObj q14 q20
          let q52 := grade (ieval (ieval next (w p)) s)
          let q74 := q26 + 1
          have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (grade (w p)) q2) => have q92 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :);
            have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q10 :);
            have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q4 i + 1))
            (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin
            (q4 i)) (@Transfer.Prog.models_empty q1) q16 :); have q90 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 S q6) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q6 q17 q7 :);
            have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Fin (q4 i) → q6 i) q15 q19 :);
            have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q89 := (fun (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → Fin (q4 (q23.run i) + 1) × (Fin (q4 (q23.run i)) → q6 (q23.run i)))
            (q25 : Rep q23.stage p q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (grade (w p)) _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q5 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
            (fun i => 1) q29 (@Transfer.tr_std q23.stage ℕ 1) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _
            (fun i => q4 (q23.run i) + 1) (@Transfer.Prog.models_empty q23.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q4 (q23.run i) + 1))
            (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q23.run i))) (@Transfer.Prog.models_empty q23.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q6
            (q23.run i)) q35 (Rep.reidx q7 q23) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Fin (q4
            (q23.run i)) → q6 (q23.run i)) q33 q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q39 _ p _ q24 q38 q25 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q14 q20 p) _ q40 :);
            have q42 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (ifst p) (fun i => ⟨PUnit.unit, q4 (q23.run i) + 1⟩)
            (fun i => (q24 i).1) q32 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 (ifst p)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => (q24 i).1.val) q28 q43 :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (grade (w p) + q26) _ (fun i => q2 (q23.run i) + (q24 i).1.val) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q44) :);
            have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q23.run i)) q45 (Rep.reidx q5 q23) :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q88 := (fun
            (q48 : Reidx q23.stage) (q49 : ∀ (i : ShelfModel.Sample), q2 (q23.run (q48.run i)) + (q24 (q48.run i)).1.val ≤ q4 (q23.run (q48.run i))) => have q86 := (fun (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q48.stage q52 q50) =>
            have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q52 _ q50 (@Transfer.Prog.models_empty q48.stage) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (grade (w p)) _ (fun i => q2 (q23.run
            (q48.run i))) q53 (Rep.reidx (Rep.reidx q3 q23) q48) :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q54 :); have q85 := (fun (q56 : Reidx q48.stage) (q57 : ∀ (i : ShelfModel.Sample), q50 (q56.run i) < q2
            (q23.run (q48.run (q56.run i)))) => have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q23.run (q48.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx
            (Rep.reidx q5 q23) q48) q56) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q58 (@Transfer.tr_std q56.stage ℕ 1) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat n 1) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q4 (q23.run (q48.run (q56.run i))) + 1) (@Transfer.Prog.models_empty q56.stage) q60 :);
            have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 (q23.run (q48.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage)
            (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q6 (q23.run (q48.run (q56.run i)))) q62 (Rep.reidx (Rep.reidx
            (Rep.reidx q7 q23) q48) q56) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => Fin (q4 (q23.run
            (q48.run (q56.run i))) + 1)) (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q61) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Fin (q4
            (q23.run (q48.run (q56.run i)))) → q6 (q23.run (q48.run (q56.run i)))) q65 q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q39 _ p _ (fun i => q24 (q48.run (q56.run i))) q66 (@Rep.reidx _ I _ p _
            (@Rep.reidx _ I _ p q24 q25 q48) q56) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q14 q20 p) _ q67 :); have q69 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q14
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q11) (ifst p) (fun i => ⟨PUnit.unit, q4 (q23.run (q48.run (q56.run i))) + 1⟩) (fun i => (q24 (q48.run (q56.run i))).1) q61 q68 :);
            have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q11 (ifst p)) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => (q24 (q48.run (q56.run i))).1.val)
            (@Transfer.Prog.models_empty q56.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q23.run (q48.run (q56.run i)))) q71 (Rep.reidx (Rep.reidx (Rep.reidx q5 q23) q48) q56) :);
            have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q52 _ (fun i => q50 (q56.run i)) (@Transfer.Prog.models_empty q56.stage)
            (Rep.reidx q51 q56) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q26 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q71 (@Transfer.tr_std q56.stage ℕ 1)) :);
            have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q74 _ (fun i => (q24 (q48.run (q56.run i))).1.val + 1) q75 q76 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℕ instAddNat q52 q74) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q52 + q74) _ (fun i => q50 (q56.run i) + ((q24 (q48.run (q56.run i))).1.val + 1))
            (@Transfer.Prog.models_empty q56.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q23.run (q48.run (q56.run i)))) q79 (Rep.reidx (Rep.reidx (Rep.reidx q5 q23) q48) q56) :);
            have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q80 :); have q83 := (fun (q82 : ShelfModel.Sample) => q0 _ _ _ (q49 (q56.run q82)) _ (q57 q82) :); have q84 := (Transfer.finish _ _
            (Transfer.tr_and _ _ _ _ q73 q81) q83 :); (Transfer.doneBase q56.stage _ q84 :) :); (Transfer.dischargeProof _ _ _ lt _ q55 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48.stage Type ℕ) q86 :) :);
            (Transfer.dischargeProof _ _ _ hy _ q47 q88 :) :); (Transfer.discharge _ _ I _ _ q22 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q94 :)
          exact Transfer.doneClose _ _ q96); rename_i qc1 qc0; clear S descend n qc1 qc0 e next step gn I w f r rz wr this p hp okp pf s oky lt gt hy; intro capture n S p hy capture lt)
      omega
    obtain ⟨q,qt,wq⟩ : ∃ q : I, hval (ifst q) = hval (ifst p) + 1 ∧ w q = next (w p) s := by
      unfold w
      have lt := ht.1
      (suffices q0 : ∀ (x38 : ℕ), ∀ {x39 : Type}, ∀ (x40 : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x38 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
         (Fin x38 → x39)), (x40.1.val < x38) → ∀ {x42 : Type}, ∀ (x43 : x42 → x39 → x42), ∀ (x44 : x42), ∀ (x45 : x39), @Exists (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x38 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x38 → x39)) (fun
         (q : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x38 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x38 → x39)) => @And (@Eq ℕ q.1.val (@HAdd.hAdd ℕ ℕ ℕ _ x40.1.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
         (trajectory x43 x44 q.2 q.1.val = x43 (trajectory x43 x44 x40.2 x40.1.val) x45)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q6 := GermKit.U.standard Type
          let q10 := n + 1
          let q13 := HFin q10
          let q19 := Arr (HFin n) S
          let q35 := ProdObj q13 q19
          let q40 := hval (ifst p)
          let q57 := Arr X (Arr S X)
          let q163 := walk next x (isnd p) q40
          let q164 := ieval next q163
          have q221 := fun (q170 : ShelfModel.Stage) => have q219 := (fun (q171 : ShelfModel.Sample → Type) (q172 : Rep q170 X q171) => have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ q171
            (@Transfer.Prog.models_empty q170) q172 :); have q217 := (fun (q173 : ShelfModel.Sample → Type) (q174 : Rep q170 S q173) => have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ q173
            (@Transfer.Prog.models_empty q170) q174 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ q171 q176 q172 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :);
            have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr S X) _ (fun i => q173 i → q171 i) q175 q178 :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q179 :); have q216 := (fun
            (q181 : Reidx q170) (q182 : (i : ShelfModel.Sample) → q171 (q181.run i) → q173 (q181.run i) → q171 (q181.run i)) (q183 : Rep q181.stage next q182) => have q214 := (fun (q184 : Reidx q181.stage)
            (q185 : (i : ShelfModel.Sample) → q171 (q181.run (q184.run i))) (q186 : Rep q184.stage x q185) => have q212 := (fun (q187 : ShelfModel.Sample → ℕ) (q188 : Rep q184.stage n q187) => have q189 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ n _ q187 (@Transfer.Prog.models_empty q184.stage) q188 :); have q190 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
            (HFin n) _ (fun i => Fin (q187 i)) (@Transfer.Prog.models_empty q184.stage) q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q173 (q181.run (q184.run i))) q191 (Rep.reidx
            (Rep.reidx q174 q181) q184) :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q192 :); have q211 := (fun (q194 : Reidx q184.stage) (q195 : (i : ShelfModel.Sample) → Fin (q187 (q194.run i)) → q173
            (q181.run (q184.run (q194.run i)))) (q196 : Rep q194.stage (isnd p) q195) => have q199 := (Rep.reidx (Rep.reidx (Rep.reidx q172 q181) q184) q194 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ (fun i =>
            q171 (q181.run (q184.run (q194.run i)))) (@Transfer.Prog.models_empty q194.stage) q199 :); have q201 := (Rep.reidx (Rep.reidx (Rep.reidx q174 q181) q184) q194 :); have q202 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q6 _ S _ (fun i => q173 (q181.run (q184.run (q194.run i)))) q200 q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q57 _ next _ (fun i => q182 (q184.run (q194.run i))) q202
            (@Rep.reidx _ q57 _ next _ (@Rep.reidx _ q57 _ next q182 q183 q184) q194) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ x _ (fun i => q185 (q194.run i)) q203 (Rep.reidx q186 q194) :);
            have q205 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q187 (q194.run i)) q204 (Rep.reidx q188 q194) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.1.2) q19 _
            (isnd p) _ q195 q205 q196 :); have q209 := (fun (q197 : ShelfModel.Sample → ℕ) (q198 : Rep q194.stage q40 q197) => have q207 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ q197 q206 q198 :);
            have q208 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ => trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ X _ q207 q199 :); (Transfer.doneBase q194.stage _ q208 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q194.stage Type ℕ) q209 :) :); (Transfer.discharge _ _ q19 _ _ q193 q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q184.stage Type ℕ) q212 :) :); (Transfer.discharge _ _ _ _ _
            (Rep.reidx q172 q181) q214 :) :); (Transfer.discharge _ _ q57 _ _ q180 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q170 (Type 1) Type) q217 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q170 (Type 1) Type) q219 :)
          have q233 := @instAddHy._proof_1 ℕ instAddNat q40 1
          have q252 := fun (q1 : ShelfModel.Stage) => have q250 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q8 :);
            have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :);
            have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
            have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q15 :); have q248 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) =>
            have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ q4 q16 q5 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _
            (fun i => Fin (q2 i) → q4 i) q14 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q247 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Fin (q2 (q22.run i) + 1) × (Fin (q2
            (q22.run i)) → q4 (q22.run i))) (q24 : Rep q22.stage p q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q22.stage ℕ 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q26 :);
            have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 (q22.run i) + 1) (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i =>
            Fin (q2 (q22.run i) + 1)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q31 := (Transfer.Prog.models_push _
            (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q4 (q22.run i)) q31
            (Rep.reidx q5 q22) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (q2 (q22.run i)) → q4 (q22.run i)) q29 q33 :);
            have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q35 _ p _ q23 q34 q24 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q13 q19 p) _ q36 :); have q38 := (@Transfer.Prog.models_push q22.stage
            ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q10) (ifst p) (fun i => ⟨PUnit.unit, q2 (q22.run i) + 1⟩) (fun i => (q23 i).1) q28 q37 :);
            have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q10 (ifst p)) _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i => (q23 i).1.val)
            (@Transfer.Prog.models_empty q22.stage) q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q22.run i)) q41 (Rep.reidx q3 q22) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q42 :); have q246 := (fun (q44 : Reidx q22.stage) (q45 : ∀ (i : ShelfModel.Sample), (q23 (q44.run i)).1.val < q2 (q22.run (q44.run i))) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _
            (fun i => q4 (q22.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q5 q22) q44) :); have q244 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q44.stage X q46) =>
            have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ q46 (@Transfer.Prog.models_empty q44.stage) q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ q46 q49 q47 :);
            have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr S X) _ (fun i => q4 (q22.run (q44.run i)) → q46 i) q48 q51 :);
            have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q243 := (fun (q54 : Reidx q44.stage) (q55 : (i : ShelfModel.Sample) → q46 (q54.run i) → q4 (q22.run (q44.run (q54.run i))) → q46 (q54.run i))
            (q56 : Rep q54.stage next q55) => have q241 := (fun (q58 : Reidx q54.stage) (q59 : (i : ShelfModel.Sample) → q46 (q54.run (q58.run i))) (q60 : Rep q58.stage x q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q5 q22) q44) q54) q58 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q22) q44) q54) q58 :); have q240 := (fun (q62 : Reidx q58.stage) (q63 : (i : ShelfModel.Sample) → q4 (q22.run (q44.run (q54.run
            (q58.run (q62.run i)))))) (q64 : Rep q62.stage s q63) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q22.run (q44.run (q54.run (q58.run (q62.run i))))))
            (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q65 q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q66 (@Transfer.tr_std q62.stage ℕ 1) :);
            have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 (q22.run (q44.run (q54.run (q58.run
            (q62.run i))))) + 1) (@Transfer.Prog.models_empty q62.stage) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => Fin (q2
            (q22.run (q44.run (q54.run (q58.run (q62.run i))))) + 1)) (@Transfer.Prog.models_empty q62.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q22.run (q44.run (q54.run
            (q58.run (q62.run i))))))) (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q4 (q22.run (q44.run (q54.run
            (q58.run (q62.run i)))))) q72 (Rep.reidx q61 q62) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (q2 (q22.run
            (q44.run (q54.run (q58.run (q62.run i)))))) → q4 (q22.run (q44.run (q54.run (q58.run (q62.run i)))))) q71 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :); have q92 := (Rep.reidx
            (@Rep.reidx _ I _ p _ (@Rep.reidx _ I _ p _ (@Rep.reidx _ I _ p q23 q24 q44) q54) q58) q62 :); have q153 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q54) q58) q62 :);
            have q234 : (∀ (q77 : Obj.El I), ∀ (q78 : Reidx q62.stage), ∀ (q79 : (i : ShelfModel.Sample) → Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) + 1) × (Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run
              (q78.run i))))))) → q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))))), (Rep q78.stage q77 q79) → @Transfer.Tr q78.stage (hval (ifst q77) = Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
              (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q40) 1) (fixed ℕ) q233 ∧ walk next x (isnd q77) (hval
              (ifst q77)) = ieval q164 s) (fun (i : ShelfModel.Sample) => @And (@Eq ℕ (@Fin.val ((@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Nat) => Fin
              (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Nat) ρ)) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Nat) PUnit.unit (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run
              (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q79 i))).1.2) ((@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Nat) => Fin (@Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Nat) ρ)) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Nat) PUnit.unit (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22
              (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
              (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q79 i))).2)) (@HAdd.hAdd ℕ ℕ ℕ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Nat) (fun (ρ : @Sigma Unit fun
              (ρ : Unit) => Nat) => Nat) (@Sigma.mk Unit (fun (ρ : Unit) => Nat) Unit.unit (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat
              (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58
              (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))))
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q23 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).1.2) ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Nat) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Nat) => Nat)
              (@Sigma.mk Unit (fun (ρ : Unit) => Nat) Unit.unit (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat
              (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58
              (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))))
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q23 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))).2))) (@Eq (@Sigma.snd Unit (fun ρ => Type) (@Sigma.fst ((_ : Unit) × Type) (fun ρ => Type) (@Sigma.fst
              ((_ : (_ : Unit) × Type) × Type) (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst
              ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
              (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
              (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run
              (q54.run (q58.run (q62.run (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩)))))))) (@trajectory (@Sigma.snd Unit (fun ρ => Type) (@Sigma.fst ((_ : Unit) × Type) (fun ρ => Type) (@Sigma.fst ((_ : (_ : Unit) × Type) × Type)
              (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst
              ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
              (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
              (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run
              (q54.run (q58.run (q62.run (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩)))))))) (@Sigma.snd ((_ : Unit) × Type) (fun ρ => Type) (@Sigma.fst ((_ : (_ : Unit) × Type) × Type) (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst
              ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ)
              (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
              ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run
              (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run (q54.run (q58.run (q62.run
              (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩))))))) (@Sigma.snd ((_ : (_ : Unit) × Type) × Type) (fun ρ => ρ.fst.snd → ρ.snd → ρ.fst.snd) (@Sigma.fst ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd))
              (fun ρ => ρ.fst.fst.snd) (@Sigma.fst ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst
              ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
              ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run
              (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run (q54.run (q58.run (q62.run
              (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩)))))) (@Sigma.snd ((ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) (fun ρ => ρ.fst.fst.snd) (@Sigma.fst
              ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ)
              (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
              (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run
              (q54.run (q58.run (q62.run (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩))))) (@Sigma.snd ((ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) (fun ρ => ℕ) (@Sigma.fst
              ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
              ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run
              (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run (q54.run (q58.run (q62.run
              (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩)))) (@Sigma.snd ((_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) (fun ρ => Fin ρ.snd → ρ.fst.fst.fst.snd) (@Sigma.fst
              ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ) (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run
              (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run (q54.run (q58.run (q62.run
              (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩))) (@Sigma.snd ((ρ : (_ : (ρ : (ρ : (_ : (_ : Unit) × Type) × Type) × (ρ.fst.snd → ρ.snd → ρ.fst.snd)) × ρ.fst.fst.snd) × ℕ) × (Fin ρ.snd → ρ.fst.fst.fst.snd)) (fun ρ => ℕ)
              (⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run
              (q54.run (q58.run (q62.run (q78.run i))))))⟩, (q79 i).2⟩, (q79 i).1.val⟩))) ((@Sigma.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) fun
              (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) → @Sigma.snd (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) (fun
              (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
              Type) ρ) → @Sigma.snd (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) (@Sigma.fst (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) (fun
              (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) → @Sigma.snd (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) ρ)))
              (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) =>
              Type) ρ) → @Sigma.snd (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) => Type) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit (q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))))) (q46 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))) (q55 (@Reidx.run (@Reidx.stage
              (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))) (@trajectory (q46 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))) (q4 (@Reidx.run q1 q22
              (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q55 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))) (q59 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@Prod.snd (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run
              (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44
              (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q23 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run
              (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62
              (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run
              (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
              (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q23 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))))))) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))).1.2 (@Sigma.mk (@Sigma (@Sigma
              (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
              Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) → @Sigma.snd
              (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst
              (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) → @Sigma.snd (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
              Type) => Type) ρ) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) (@Sigma.fst (@Sigma
              (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) =>
              Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type) (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) → @Sigma.snd
              (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) ρ))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) => Type) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) => @Sigma.snd PUnit.{1} (fun (x : PUnit.{1}) => Type)
              (@Sigma.fst (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) ρ) → @Sigma.snd (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun
              (x : PUnit.{1}) => Type) => Type) ρ) (@Sigma.mk (@Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) (fun (x : @Sigma PUnit.{1} fun (x : PUnit.{1}) => Type) => Type) (@Sigma.mk PUnit.{1} (fun (x : PUnit.{1}) => Type) PUnit.unit (q4
              (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))))) (q46 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))) (q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))) (@trajectory (q46 (@Reidx.run
              (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62
              (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))) (q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q55 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))) (q59 (@Reidx.run (@Reidx.stage
              (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))) (q2 (@Reidx.run q1 q22 (@Reidx.run
              (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@Prod.snd (Fin (@HAdd.hAdd Nat Nat Nat
              (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58
              (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))))
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q23 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run
              (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Prod.fst (Fin (@HAdd.hAdd Nat Nat Nat
              (@instHAdd Nat instAddNat) (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58
              (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i)))))))
              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Fin (q2 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) → q4 (@Reidx.run q1 q22 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))) (q23 (@Reidx.run (@Reidx.stage q1 q22) q44 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q22) q44) q54 (@Reidx.run (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
              (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))))))))))) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q22) q44) q54) q58) q62) q78 i))).2)))) := (fun (q77 : Obj.El I)
            (q78 : Reidx q62.stage) (q79 : (i : ShelfModel.Sample) → Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) + 1) × (Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))) → q4 (q22.run (q44.run
            (q54.run (q58.run (q62.run (q78.run i)))))))) (q80 : Rep q78.stage q77 q79) => have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q65 q62) q78)) (@Transfer.tr_std _ ℕ _)) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q10 _ (fun i => q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) + 1) (@Transfer.Prog.models_empty q78.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i =>
            Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))))) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
            (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q65 q62) q78))) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q4 (q22.run (q44.run (q54.run (q58.run (q62.run
            (q78.run i))))))) q83 (@Rep.reidx _ q6 _ S _ (Rep.reidx q61 q62) q78) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i =>
            Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) + 1)) (@Transfer.Prog.models_empty q78.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q6 _ q19 _ (fun i => Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))) → q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))) q86 q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2 × ρ.2) q35 _ q77 _ q79 q87 q80 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q13 q19 q77) _ q88 :); have q90 := (@Transfer.Prog.models_push q78.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q13
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q10) (ifst q77) (fun i => ⟨PUnit.unit, q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) + 1⟩) (fun i => (q79 i).1) q82 q89 :);
            have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q10 (ifst q77)) _ q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) q35 _ p _ (fun i => q23 (q44.run (q54.run (q58.run (q62.run
            (q78.run i)))))) q87 (Rep.reidx q92 q78) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q13 q19 p) _ q93 :); have q95 := (@Transfer.Prog.models_push q78.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q13
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q10) (ifst p) (fun i => ⟨PUnit.unit, q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) + 1⟩) (fun i => (q23 (q44.run (q54.run (q58.run
            (q62.run (q78.run i)))))).1) q82 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q10 (ifst p)) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i => (q23 (q44.run
            (q54.run (q58.run (q62.run (q78.run i)))))).1.val) (@Transfer.Prog.models_empty q78.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q97 (@Transfer.tr_std q78.stage ℕ 1) :);
            have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q40 1) _ q98 :); let q100 := (hval (ifst q77) :); have q152 := (fun (q101 : ShelfModel.Stage) => have q150 := (fun (q102 : ShelfModel.Sample → Type)
            (q103 : Rep q101 X q102) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ q102 (@Transfer.Prog.models_empty q101) q103 :); have q148 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q101 S q104) =>
            have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ q104 (@Transfer.Prog.models_empty q101) q105 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ q102 q107 q103 :);
            have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr S X) _ (fun i => q104 i → q102 i) q106 q109 :);
            have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q110 :); have q147 := (fun (q112 : Reidx q101) (q113 : (i : ShelfModel.Sample) → q102 (q112.run i) → q104 (q112.run i) → q102 (q112.run i))
            (q114 : Rep q112.stage next q113) => have q145 := (fun (q115 : Reidx q112.stage) (q116 : (i : ShelfModel.Sample) → q102 (q112.run (q115.run i))) (q117 : Rep q115.stage x q116) => have q143 := (fun (q118 : ShelfModel.Sample → ℕ)
            (q119 : Rep q115.stage n q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q118 (@Transfer.Prog.models_empty q115.stage) q119 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q118 i)) (@Transfer.Prog.models_empty q115.stage) q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q6 _ S _ (fun i => q104 (q112.run (q115.run i))) q122 (Rep.reidx (Rep.reidx q105 q112) q115) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q142 := (fun (q125 : Reidx q115.stage)
            (q126 : (i : ShelfModel.Sample) → Fin (q118 (q125.run i)) → q104 (q112.run (q115.run (q125.run i)))) (q127 : Rep q125.stage (isnd q77) q126) => have q130 := (Rep.reidx (Rep.reidx (Rep.reidx q103 q112) q115) q125 :);
            have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ (fun i => q102 (q112.run (q115.run (q125.run i)))) (@Transfer.Prog.models_empty q125.stage) q130 :); have q132 := (Rep.reidx (Rep.reidx
            (Rep.reidx q105 q112) q115) q125 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q104 (q112.run (q115.run (q125.run i)))) q131 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2 → ρ.2 → ρ.1.2) q57 _ next _ (fun i => q113 (q115.run (q125.run i))) q133 (@Rep.reidx _ q57 _ next _ (@Rep.reidx _ q57 _ next q113 q114 q115) q125) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ x _
            (fun i => q116 (q125.run i)) q134 (Rep.reidx q117 q125) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q118 (q125.run i)) q135 (Rep.reidx q119 q125) :);
            have q137 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2 → ρ.1.1.1.2) q19 _ (isnd q77) _ q126 q136 q127 :); have q140 := (fun (q128 : ShelfModel.Sample → ℕ) (q129 : Rep q125.stage q100 q128) =>
            have q138 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q100 _ q128 q137 q129 :); have q139 := (Transfer.Prog.fits _ (fun ρ => ρ.1.1.1.1.1.1.2) (fun ρ => trajectory ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ X _ q138 q130 :);
            (Transfer.doneBase q125.stage _ q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125.stage Type ℕ) q140 :) :); (Transfer.discharge _ _ q19 _ _ q124 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q115.stage Type ℕ) q143 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q103 q112) q145 :) :); (Transfer.discharge _ _ q57 _ _ q111 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101
            (Type 1) Type) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type 1) Type) q150 :) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ (fun i => q46 (q54.run (q58.run (q62.run
            (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q153 q78) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))) q154
            (@Rep.reidx _ q6 _ S _ (Rep.reidx q61 q62) q78) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q57 _ next _ (fun i => q55 (q58.run (q62.run (q78.run i)))) q155 (@Rep.reidx _ q57 _ next _
            (@Rep.reidx _ q57 _ next _ (@Rep.reidx _ q57 _ next q55 q56 q58) q62) q78) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ x _ (fun i => q59 (q62.run (q78.run i))) q156 (Rep.reidx
            (Rep.reidx q60 q62) q78) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))) q157 (@Rep.reidx _ _ _ n _
            (Rep.reidx q65 q62) q78) :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q13 q19 q77) _ q88 :); have q160 := (@Transfer.Prog.models_push q78.stage
            ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.1.2) q19 (Transfer.Prog.push
            ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) X
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q6 Transfer.Prog.empty X) S) next) x) n) (isnd q77) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run
            (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩) (fun i => (q79 i).2) q158 q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q100 _
            (fun i => (q79 i).1.val) q160 q91 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q152) _ q161 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ S _ (fun i => q4 (q22.run (q44.run
            (q54.run (q58.run (q62.run (q78.run i))))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ q6 _ S _ (Rep.reidx q61 q62) q78) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ X _ (fun i => q46 (q54.run
            (q58.run (q62.run (q78.run i))))) q165 (Rep.reidx q153 q78) :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Arr S X) _ (fun i =>
            q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) → q46 (q54.run (q58.run (q62.run (q78.run i))))) q154 q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q57 _ next _ (fun i => q55 (q58.run
            (q62.run (q78.run i)))) q168 (@Rep.reidx _ q57 _ next _ (@Rep.reidx _ q57 _ next _ (@Rep.reidx _ q57 _ next q55 q56 q58) q62) q78) :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q13 q19 p) _ q93 :);
            have q223 := (@Transfer.Prog.models_push q78.stage ((_ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) × ℕ) (fun ρ => Fin ρ.2 → ρ.1.1.1.2) q19 (Transfer.Prog.push
            ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) × ρ.1.1.2) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2 → ρ.1.2)) (fun ρ => ρ.1.1.2) X
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → ρ.1.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q6 Transfer.Prog.empty X) S) next) x) n) (isnd p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩, q55 (q58.run (q62.run
            (q78.run i)))⟩, q59 (q62.run (q78.run i))⟩, q2 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i))))))⟩) (fun i => (q23 (q44.run (q54.run (q58.run (q62.run (q78.run i)))))).2) q158 q222 :);
            have q224 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q40 _ (fun i => (q23 (q44.run (q54.run (q58.run (q62.run (q78.run i)))))).1.val) q223 q96 :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q221) _ q224 :); have q226 := (@Transfer.Prog.models_push q78.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) X (Transfer.Prog.push
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q57 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty X) (Arr S X)) next) q163
            (fun i => ⟨⟨⟨PUnit.unit, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q4 (q22.run (q44.run (q54.run (q58.run (q62.run (q78.run i)))))) → q46 (q54.run (q58.run (q62.run (q78.run i))))⟩, q55 (q58.run (q62.run (q78.run i)))⟩)
            (fun i => trajectory (q55 (q58.run (q62.run (q78.run i)))) (q59 (q62.run (q78.run i))) (q23 (q44.run (q54.run (q58.run (q62.run (q78.run i)))))).2 (q23 (q44.run (q54.run (q58.run (q62.run (q78.run i)))))).1.val) q169 q225 :);
            have q227 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 X (Arr S X) next q163) _ q226 :); have q228 := (@Transfer.Prog.models_push q78.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr S X)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty S) X) q164 (fun i => ⟨⟨PUnit.unit, q4 (q22.run (q44.run (q54.run (q58.run (q62.run
            (q78.run i))))))⟩, q46 (q54.run (q58.run (q62.run (q78.run i))))⟩) (fun i => q55 (q58.run (q62.run (q78.run i))) (trajectory (q55 (q58.run (q62.run (q78.run i)))) (q59 (q62.run (q78.run i))) (q23 (q44.run (q54.run (q58.run
            (q62.run (q78.run i)))))).2 (q23 (q44.run (q54.run (q58.run (q62.run (q78.run i)))))).1.val)) q166 q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ s _ (fun i => q63 (q78.run i)) q228
            (@Rep.reidx _ S _ s q63 q64 q78) :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S X q164 s) _ q229 :); have q231 := (Transfer.tr_eq _ _ (walk next x (isnd q77) q100) (ieval q164 s) _ _ q162 q230 :);
            (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ q100 _ _ _ q91 q99) q231 :) :); have q235 := (@Transfer.tr_ex q62.stage I (fun i => Fin (q2 (q22.run (q44.run (q54.run (q58.run (q62.run i))))) + 1) × (Fin (q2 (q22.run (q44.run
            (q54.run (q58.run (q62.run i)))))) → q4 (q22.run (q44.run (q54.run (q58.run (q62.run i))))))) (fun q => hval (ifst q) = q40 + 1 ∧ walk next x (isnd q) (hval (ifst q)) = ieval q164 s) (fun i q => q.1.val = (q23 (q44.run (q54.run
            (q58.run (q62.run i))))).1.val + 1 ∧ trajectory (q55 (q58.run (q62.run i))) (q59 (q62.run i)) q.2 q.1.val = q55 (q58.run (q62.run i)) (trajectory (q55 (q58.run (q62.run i))) (q59 (q62.run i)) (q23 (q44.run (q54.run (q58.run
            (q62.run i))))).2 (q23 (q44.run (q54.run (q58.run (q62.run i))))).1.val) (q63 i)) q76 q234 :); have q238 := (fun (q236 : ShelfModel.Sample) => @q0 _ _ _ (q45 (q54.run (q58.run (q62.run q236)))) (q46 (q54.run (q58.run
            (q62.run q236)))) (q55 (q58.run (q62.run q236))) (q59 (q62.run q236)) (q63 q236) :); (Transfer.doneBase q62.stage _ (Transfer.finish _ _ q235 q238) :) :); (Transfer.discharge _ _ _ _ _ q61 q240 :) :);
            (Transfer.discharge _ _ _ _ _ (Rep.reidx q47 q54) q241 :) :); (Transfer.discharge _ _ q57 _ _ q53 q243 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage (Type 1) Type) q244 :) :);
            (Transfer.dischargeProof _ _ _ lt _ q43 q246 :) :); (Transfer.discharge _ _ I _ _ q21 q247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q248 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q250 :)
          exact Transfer.doneClose _ _ q252); rename_i qc2 qc1 qc0; clear X S descend n qc2 qc1 e next grade ok merit step x hx gn lg lo lm mx I w f r rz wr this p hp okp pf s oky qc0 gt hy ht lt; intro n S p lt X next x s)
      obtain ⟨u,hu⟩ := change next x p.2 _ lt s
      exact ⟨(⟨_,by omega⟩,u),rfl,hu⟩
    apply gt.not_ge
    simpa [f,wq,qt,oky,ht.2,okp.1,okp.2] using hp q
  · exact lt_irrefl _ pf

end OAI.NumberTheory.RankCircuits.NSA.Dense
