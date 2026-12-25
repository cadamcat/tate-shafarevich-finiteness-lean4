-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Extras
public import OAI.NumberTheory.ShaAV.SF.Activation.Filler

/- Modified from ShaFiniteness.Jets.Legs; see also credits in ShaFiniteness. -/

/-!
## Comparing paths to centers

Each nontrivial ordinary step costs one formal test and a rank loss.
The distinguished (Fekete) term costs an upper triangular
substitution (preserving total degree filtration), up to overflow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical Filter

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) {P : D.arena.Zone}

private def HTotal (B : LeafOp D s none) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast
    (delta% (delta% ρ.1).2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast
    (delta% (delta% ρ.1).2) * (s * ParamV.L u ^ 2)))), (delta% ρ.2) x y ≠ 0 → (delta% (delta% (delta% y.1).2).2).val + (delta% x.2).val ≤ (delta% (delta% (delta% x.1).2).2).val + (delta% y.2).val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast
    (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast
    (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (LeafOp D s none) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) B)

private def spill (B : LeafOp D s none) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast
    (delta% (delta% ρ.1).2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast
    (delta% (delta% ρ.1).2) * (s * ParamV.L u ^ 2)))), (delta% ρ.2) x y ≠ 0 → upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s none) + (delta% x.2).val ≤ (delta% (delta% (delta% x.1).2).2).val + (delta% y.2).val)
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (LeafOp D s none) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) B)

lemma fl_apply (x : D.S) : W.fl x = isnd (isnd (W.station none x)) := by
  unfold fl
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s none)))) (x : capture_1), (Port.sub capture_2 (Port.sub Port.snd Port.snd)).get x = (capture_2.get x).2.2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := GermKit.U.standard Type
      let q8 := D.S
      let q11 := fixed (ParamV.Grid u (ParamV.lvl u none))
      let q13 := ParamV.j u q4 s none
      have q14 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q13
      let q18 := q13 ^ (u.dim + 1)
      let q21 := HFin q18
      let q23 := HFin q13
      let q26 := HPadV u.dim q13
      let q29 := StationV u q4 s none
      let q35 := HP q8 q29
      let q36 := station W none
      let q40 := hpSub q36 (hpSub hpSnd hpSnd)
      let q41 := hpGet q40
      have q48 := @hpSub._proof_1 q8 q29 q23 q36 (hpSub hpSnd hpSnd)
      let q73 := ProdObj q21 q23
      let q74 := hpGet q36
      let q75 := ieval q74 x
      let q76 := isnd q75
      have q98 := fun (q1 : ShelfModel.Stage) => have q10 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u none)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q11 _ (fun i => ParamV.Grid u (ParamV.lvl u none))
        (@Transfer.Prog.models_empty q1) q10 :); have q96 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none))
        (@Transfer.Prog.models_empty q1) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q17) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) q22
        (@Transfer.Prog.rep_readType q1 _ _ _ _ q17) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q12 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q94 := (fun
        (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q8 q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _
        (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q9 q28 :); have q31 := (Transfer.Prog.rep_readType _
        (fun ρ => Port ρ.1.2 ρ.2) _ _ q30 :); have q93 := (fun (q32 : Reidx q1) (q33 : ((i : ShelfModel.Sample) → Port (q5 (q32.run i)) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2
        (q32.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run i)) * ParamV.jScale u s none))) :)) (q34 : Rep q32.stage q36 q33) => have q91 := (fun (q37 : Reidx q32.stage)
        (q38 : (i : ShelfModel.Sample) → q5 (q32.run (q37.run i))) (q39 : Rep q37.stage x q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => q5 (q32.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage)
        (Rep.reidx (Rep.reidx q6 q32) q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q32.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q32) q37) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q37.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _
        (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))) q42 q46 :); have q49 := (@Transfer.tr_std q37.stage Type (ParamV.Grid u (ParamV.lvl u none)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q11 _ (fun i => ParamV.Grid u (ParamV.lvl u none)) (@Transfer.Prog.models_empty q37.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q21 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q18 _ _ (@Transfer.Prog.models_empty q37.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ q14 _ q45))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))) q51 q46 :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none)) :) q50 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q32.run (q37.run i))) * ParamV.jScale u s none)) :) q42 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))) q56 q46 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) q35 _ q36 _ (fun i => q33 (q37.run i)) q57 (@Rep.reidx _ q35 _ q36 q33 q34 q37) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpSnd._proof_1 q11 q26) _ q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q29 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q37.stage) q55 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q7 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none)) :) q60 q53 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))) q61 q46 :); have q63 := (@Transfer.Prog.models_push q37.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q29 q26) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q29) q26) q23) hpSnd ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)) :) (fun i =>
        Port.snd) q62 q59 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q21 q23) _ q52 :); have q65 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2)
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q26 q23) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q29 q26) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q29) q26) q23) hpSnd) hpSnd ((fun i => ⟨⟨⟨⟨PUnit.unit, ParamV.Grid u
        (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none))⟩, Port.snd⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2)) :) (fun i => Port.snd) q63 q64 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q29 q26 q23 hpSnd hpSnd) _ q65 :); have q67 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2)
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q29 q23) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q35 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q29) q23) q36) (hpSub hpSnd hpSnd) ((fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q32.run
        (q37.run i))⟩, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩, Fin (upDy
        (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩, q33 (q37.run i)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2)) :) (fun i =>
        Port.sub Port.snd Port.snd) q58 q66 :); have q68 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q8 q23) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q23) q40 (fun i => ⟨⟨PUnit.unit, q5 (q32.run (q37.run i))⟩, Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩) (fun i => Port.sub (q33
        (q37.run i)) (Port.sub Port.snd Port.snd)) q47 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q67) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q8 q23 q40) _ q68 :); have q70 := (@Transfer.Prog.models_push q37.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q23) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q23) q41 (fun i =>
        ⟨⟨PUnit.unit, q5 (q32.run (q37.run i))⟩, Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none))⟩) (fun i => (Port.sub (q33 (q37.run i)) (Port.sub Port.snd Port.snd)).get) q47 q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q8 _ x _ q38 q70 q39 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q23 q41 x) _ q71 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hpGet._proof_1 q8 q29 q36) _ (@Transfer.Prog.models_push _ _ _ q35 _ q36 _ _ q56 (@Rep.reidx _ q35 _ q36 q33 q34 q37)) :); have q78 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q8 q29) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q8) q29) q74 ((fun i => ⟨⟨PUnit.unit, q5 (q32.run
        (q37.run i))⟩, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q33 (q37.run i)).get) q56 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q8 _ x _ q38 q78 q39 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q29 q74 x) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q73 _ (fun i => Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none)) :) q50 q53 :); have q82 := (@Transfer.Prog.models_push q37.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q11 q73) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q11) q73) q75
        ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none)⟩, Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q33 (q37.run i)).get (q38 i)) q81 q80 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (@isnd._proof_1 q11 q73 q75) _ q82 :); have q84 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q21) q23) q76 ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q32.run (q37.run i))) * ParamV.jScale u s none) ^ (u.dim + 1))⟩, Fin (upDy (Nat.cast (q2 (q32.run
        (q37.run i))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => ((q33 (q37.run i)).get (q38 i)).2) q52 q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
        (@isnd._proof_1 q21 q23 q76) _ q84 :); have q86 := (Transfer.tr_eq _ _ (ieval q41 x) (isnd q76) _ _ q72 q85 :); have q89 := (fun (q87 : ShelfModel.Sample) => q0 (q2 (q32.run (q37.run q87))) (q5 (q32.run (q37.run q87))) (q33
        (q37.run q87)) (q38 q87) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q86 q89) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q6 q32) q91 :) :); (Transfer.discharge _ _ q35 _ _ q31 q93 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q96 :)
      exact Transfer.doneClose _ _ q98); clear x; intro capture capture capture x); rfl

set_option maxHeartbeats 4000000 in
lemma step_fek (hp : (F.table none).Site P) (a : F.Path none) :
    StepV W J l S (W.term F l S none P (F.quiet none)) (W.term F l S none P a) := by
  obtain ⟨c,h⟩ := (F.table none).overlap rfl hp a
  obtain ⟨B,b₁,b₂,b₃,b₄⟩ :
      ∃ B : LeafOp D s none, HTag B (((u.j D.n s none : ℝˢ) + u.k D.n s) * std c) ∧
        sided B ∧ HTotal B ∧ spill (rawMat F none P a - B * rawMat F none P (F.quiet none)) := by
    have hj := W.late none h
    (suffices q0 : ∀ (capture : ℕ), (∀ (k : ℕ), @Exists (Raw.LeafMatV u (ParamV.lvl u none) (upDy (Nat.cast capture * ParamV.jScale u s none)) k ↥D.K) (fun (x18 : Raw.LeafMatV u (ParamV.lvl u none) (upDy
       (Nat.cast capture * ParamV.jScale u s none)) k ↥D.K) => @And (Tag x18 ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s none)) + Nat.cast k) * c)) (@And (∀ (x y : Raw.LeafV u (ParamV.lvl u none) (upDy
       (Nat.cast capture * ParamV.jScale u s none)) k), x18 x y ≠ 0 → Raw.Edge x y ∧ y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) (∀ (x y : Raw.LeafV u (ParamV.lvl u none) (upDy
       (Nat.cast capture * ParamV.jScale u s none)) k), (Raw.Table.forward (F.table none) P a (upDy (Nat.cast capture * ParamV.jScale u s none)) k - x18 * Raw.Table.forward (F.table none) P (F.table none).still (upDy
       (Nat.cast capture * ParamV.jScale u s none)) k) x y ≠ 0 → upDy (Nat.cast capture * ParamV.jScale u s none) + x.2.val ≤ x.1.2.2.val + y.2.val)))) → @Exists (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (fun (B : Matrix ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) => @And (Tag B
       ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s none)) + Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c)) (@And (∀ (x : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), ∀ (y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), (@Ne ↥D.K (B x y) (@OfNat.ofNat ↥D.K (nat_lit 0)
       (@Zero.toOfNat0 ↥D.K (@ZeroMemClass.zero Amb ℂ _ _ sided._proof_1 D.K)))) → Raw.Edge x y) (@And (∀ (x : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), ∀ (y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), (@Ne ↥D.K (B x y) (@OfNat.ofNat ↥D.K (nat_lit 0) (@Zero.toOfNat0 ↥D.K
       (@ZeroMemClass.zero Amb ℂ _ _ HTotal._proof_1 D.K)))) → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) (∀ (x : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), ∀ (y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), (@Ne ↥D.K (@HSub.hSub (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) _ (Raw.Table.forward (F.table none) P a (upDy
       (Nat.cast capture * ParamV.jScale u s none)) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (@HMul.hMul (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K (@inferInstance (Fintype ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))) (@instFintypeProd
       (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))
       (@inferInstance (Fintype (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none)))) (@instFintypeProd (ParamV.Grid u
       (ParamV.lvl u none)) (Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) inferInstance (@inferInstance (Fintype (Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none)))) (@instFintypeProd (Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1))) (Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) inferInstance inferInstance)))) inferInstance)) _ _) B (Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast capture * ParamV.jScale u s none)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))))) x y) (@OfNat.ofNat ↥D.K (nat_lit 0) (@Zero.toOfNat0 ↥D.K (@ZeroMemClass.zero Amb ℂ _ _ HTotal._proof_1 D.K)))) → upDy
       (Nat.cast capture * ParamV.jScale u s none) + x.2.val ≤ x.1.2.2.val + y.2.val)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := ParamV.lvl u none
        let q8 := ParamV.jScale u s none
        let q9 := fun x => x ∈ D.K
        have q10 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q11 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q10)
        have q12 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q11
        have q13 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q12
        let q14 := u.dim + 1
        have q15 := @SubringClass.addSubgroupClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q10)
        have q16 := @ActDataV.nf u D
        have q17 := @ActDataV.gal u D
        have q18 := ParamV.instNeZeroNatLvl u none
        let q19 := F.table none
        let q21 := GermKit.U.standard Type
        let q22 := fixed (ParamV.Grid u q7)
        let q24 := ParamV.j u q4 s none
        have q25 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q14 q24
        let q29 := q24 ^ q14
        let q32 := HFin q29
        let q34 := HFin q24
        let q36 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
        let q37 := HPadV u.dim q24
        let q39 := StationV u q4 s none
        let q41 := s * ParamV.L u ^ 2
        let q43 := ParamV.k u q4 s
        let q46 := ProbeV u q4 s
        let q48 := WheelIdx D s none
        let q52 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Matrix ρ.1.2 ρ.2 (Subtype q9)
        let q54 := LeafOp D s none
        let q71 := fun (ρ : (_ : PUnit.{1}) × Type) => Matrix ρ.2 ρ.2 (Subtype q9)
        let q72 := HMatrix q48 q48 (Subtype q9)
        let q74 : (Hy ℝ) := hnatCast q24
        let q75 : (Hy ℝ) := hnatCast q43
        let q76 := q74 + q75
        let q85 := q76 * std c
        let q88 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.2 * q8) ^ q14) × Fin (upDy (Nat.cast ρ.2 * q8))) × Fin (upDy (Nat.cast ρ.2 * q41))) ((ParamV.Grid u q7 × Fin (upDy
          (Nat.cast ρ.2 * q8) ^ q14) × Fin (upDy (Nat.cast ρ.2 * q8))) × Fin (upDy (Nat.cast ρ.2 * q41))) (Subtype q9)
        let q92 : (Obj.El q72) := rawMat F none P a
        let q93 := Raw.Factory.quiet F none
        let q94 : (Obj.El q72) := rawMat F none P q93
        have q101 := @instHIdxProdObj._proof_1 q39 q46 instHIdxProdObj (instHIdxHFin q43)
        have q102 := @instHIdxProdObj._proof_1 q22 q37 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q7)) instHIdxProdObj
        have q103 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q7) GridV.instFintype
        let q105 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Fintype ρ.1.2
        have q107 := @instHIdxProdObj._proof_1 q32 q34 (instHIdxHFin q29) (instHIdxHFin q24)
        let q118 := fun (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) => Matrix ρ.1.1.1.2 ρ.1.1.2 (Subtype q9)
        have q136 := fun (q1 : ShelfModel.Stage) => have q134 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) =>
          have q132 : (∀ (q5 : Reidx q1), (∀ (i : ShelfModel.Sample) (k : ℕ), ∃ (M : Raw.LeafMatV u q7 (upDy (Nat.cast (q2 (q5.run i)) * q8)) k (Subtype q9)), Tag M ((Nat.cast (upDy (Nat.cast (q2
            (q5.run i)) * q8)) + Nat.cast k) * c) ∧ (∀ (x y : Raw.LeafV u q7 (upDy (Nat.cast (q2 (q5.run i)) * q8)) k), M x y ≠ OfNat.ofNat
            (nat_lit 0) → Raw.Edge x y ∧ y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) ∧ ∀ (x y : Raw.LeafV u q7 (upDy (Nat.cast (q2 (q5.run i)) * q8)) k), (Raw.Table.forward q19 P a (upDy (Nat.cast (q2
            (q5.run i)) * q8)) k - M * Raw.Table.forward q19 P q19.still (upDy (Nat.cast (q2 (q5.run i)) * q8)) k) x y ≠ OfNat.ofNat (nat_lit 0) → upDy (Nat.cast (q2
            (q5.run i)) * q8) + x.2.val ≤ x.1.2.2.val + y.2.val) → Transfer.Need q5.stage ShelfModel.Stage.first (∃ (x : Obj.El q54), HTag x q85 ∧ sided x ∧ HTotal x ∧ spill (q92 - x * q94))) := (fun (q5 : Reidx q1)
          (q6 : ∀ (i : ShelfModel.Sample) (k : ℕ), ∃ (M : Raw.LeafMatV u q7 (upDy (Nat.cast (q2 (q5.run i)) * q8)) k (Subtype q9)), Tag M ((Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * q8)) + Nat.cast k) * c) ∧ (∀ (x y : Raw.LeafV u q7 (upDy
          (Nat.cast (q2 (q5.run i)) * q8)) k), M x y ≠ OfNat.ofNat (nat_lit 0) → Raw.Edge x y ∧ y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) ∧ ∀ (x y : Raw.LeafV u q7 (upDy (Nat.cast (q2 (q5.run i)) * q8)) k), (Raw.Table.forward q19 P a
          (upDy (Nat.cast (q2 (q5.run i)) * q8)) k - M * Raw.Table.forward q19 P q19.still (upDy (Nat.cast (q2 (q5.run i)) * q8)) k) x y ≠ OfNat.ofNat (nat_lit 0) → upDy (Nat.cast (q2 (q5.run i)) * q8) + x.2.val ≤ x.1.2.2.val + y.2.val) =>
          have q20 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u q7) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => ParamV.Grid u q7) (@Transfer.Prog.models_empty q5.stage) q20 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 q8) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * q8)) (@Transfer.Prog.models_empty q5.stage) q27 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14 :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q28) :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q32 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) :)
          (@Transfer.Prog.models_empty q5.stage) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q34 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * q8))) q33 (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q37 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8)) :) q23 (Transfer.Prog.rep_readType _ q36 _ _ q35) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q39 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8)) :)
          (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_readType _ q36 _ _ q38) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q41) _ q26 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q43 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * q41)) (@Transfer.Prog.models_empty q5.stage) q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q47 := (Transfer.Prog.models_push _
          (fun ρ => Type) q21 _ q46 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * q41))) q40 q45 :); let q49 := (fun i => (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q41)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q48 _ q49 (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_readType _ q36 _ _ q47) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q48 _ q49 q50 (Transfer.Prog.rep_readType _ q36 _ _ q47) :);
          have q128 : (∀ (q53 : Obj.El q54), ∀ (q55 : Reidx q5.stage), ∀ (q56 : (i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q41))) (Subtype q9)), (Rep q55.stage q53 q56) → @Transfer.Tr q55.stage (HTag q53 q85 ∧ sided q53 ∧ HTotal q53 ∧ spill (q92 - q53 * q94)) (fun (i : ShelfModel.Sample) => @And (@Tag D.K
            (@Sigma.snd (PUnit.{1}) (fun x => Type) (@Sigma.fst ((_ : PUnit.{1}) × Type) q71 (@Sigma.fst (Sigma q71) (fun ρ => ℝ) (⟨⟨⟨(), (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast
            (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩, q56 i⟩, (Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) + Nat.cast (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))) * c⟩)))) (@Sigma.snd ((_ : PUnit.{1}) × Type) q71 (@Sigma.fst (Sigma q71) (fun ρ => ℝ) (⟨⟨⟨(), (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2
            (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩, q56 i⟩, (Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) * c⟩)))
            (@Sigma.snd (Sigma q71) (fun ρ => ℝ) (⟨⟨⟨(), (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩, q56 i⟩, (Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) * c⟩))) (@And (∀ (x : @Prod (@Prod (ParamV.Grid u q7) (@Prod (@Fin
            (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _
            (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ)
            (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q41)))), ∀ (y : @Prod (@Prod (ParamV.Grid u q7) (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1})
            (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88
            (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run
            (q55.run i))⟩, q56 i⟩)))) q41)))), (@Ne (Subtype q9) (@Sigma.snd ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩) x y) 0) → Raw.Edge x y) (@And (∀ (x : @Prod (@Prod (ParamV.Grid u q7) (@Prod (@Fin
            (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _
            (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ)
            (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q41)))), ∀ (y : @Prod (@Prod (ParamV.Grid u q7) (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1})
            (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88
            (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run
            (q55.run i))⟩, q56 i⟩)))) q41)))), (@Ne (Subtype q9) (@Sigma.snd ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, q56 i⟩) x y) 0) → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) (∀ (x : @Prod (@Prod (ParamV.Grid u q7)
            (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2
            (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩)))) q41)))), ∀ (y : @Prod (@Prod (ParamV.Grid u q7) (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88
            (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run
            (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run
            (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q41)))), (@Ne (Subtype q9) (@Sigma.snd ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩) x y) 0) → @LE.le ℕ _
            (@HAdd.hAdd ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) (@Fin.val
            (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q41)) (@Prod.snd (@Prod
            (ParamV.Grid u q7) (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41))⟩)))) q41))) x))) (@HAdd.hAdd ℕ ℕ ℕ _ (@Fin.val (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run
            (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) (@Prod.snd (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2
            (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run
            (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8))) (@Prod.snd (ParamV.Grid u q7) (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst
            ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst
            ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy
            (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)))) (@Prod.fst (@Prod (ParamV.Grid u q7) (@Prod (@Fin (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd
            (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) q14)) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _
            (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8))))) (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _
            (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q41))) x)))) (@Fin.val (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _
            (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q41)) (@Prod.snd (@Prod (ParamV.Grid u q7) (@Prod (@Fin
            (@HPow.hPow ℕ ℕ ℕ _ (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8)) q14))
            (@Fin (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run
            (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q8))))) (@Fin
            (@upDy (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Sigma.snd (PUnit.{1}) (fun x => ℕ) (@Sigma.fst ((_ : PUnit.{1}) × ℕ) q88 (⟨⟨(), q2 (q5.run (q55.run i))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
            (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩)))) q41))) y))))))) :) := (fun
          (q53 : Obj.El q54) (q55 : Reidx q5.stage) (q56 : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q55.run i))) * q41))) ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))) (Subtype q9) :)) (q57 : Rep q55.stage q53 q56) => have q58 := (@Transfer.tr_std q55.stage Type (ParamV.Grid u q7) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i =>
          ParamV.Grid u q7) (@Transfer.Prog.models_empty q55.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))
          (@Transfer.Prog.models_empty q55.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ _ _
          (Rep.reidx q3 q5) q55))) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14 :) (@Transfer.Prog.models_empty q55.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q60) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q32 _ (fun i => Fin (upDy (Nat.cast (q2
          (q5.run (q55.run i))) * q8) ^ q14) :) (@Transfer.Prog.models_empty q55.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q34 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) q63
          (@Transfer.Prog.rep_readType _ _ _ _ _ q60) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q37 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8)) :) q59 (Transfer.Prog.rep_readType _ q36 _ _ q64) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q39 _ (fun i => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) :) (@Transfer.Prog.models_empty q55.stage) (Transfer.Prog.rep_readType _ q36 _ _ q65) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q43 _ (fun i => upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) (@Transfer.Prog.models_empty q55.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q41) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q55))) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _
          (fun ρ => Type) q21 _ q46 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) q66 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q48 _ (fun i => (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2
          (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) :) (@Transfer.Prog.models_empty q55.stage)
          (Transfer.Prog.rep_readType _ q36 _ _ q69) :); have q73 := (Transfer.Prog.models_push _ q71 q72 _ q53 _ q56 q70 q57 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q24) _ q60 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q74 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) (@Transfer.Prog.models_empty q55.stage) q77 :);
          have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q43) _ q67 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q75 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))) q78 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q74 q75) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q76 _ (fun i => Nat.cast
          (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) (@Transfer.Prog.models_empty q55.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (std c) _ (fun i => c) q82 (@Transfer.tr_std q55.stage ℝ c) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q76 (std c)) _ q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ q85 _ (fun i => (Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) * c) q73 q84 :); have q87 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Tag ρ.1.2 ρ.2) _ _ q86 :); have q89 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.1.2 * q8) ^ q14) × Fin (upDy (Nat.cast ρ.1.2 * q8))) × Fin (upDy
          (Nat.cast ρ.1.2 * q41))), ρ.2 x y ≠ 0 → Raw.Edge x y : (Sigma q88 → Prop)) :) _ _ (@Transfer.Prog.models_push _ _ _ q54 _ q53 _ q56 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q55.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q55)) q57) :); have q90 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.1.2 * q8) ^ q14) × Fin (upDy (Nat.cast ρ.1.2 * q8))) × Fin (upDy
          (Nat.cast ρ.1.2 * q41))), ρ.2 x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val : (Sigma q88 → Prop)) :) _ _ (@Transfer.Prog.models_push _ _ q88 q54 _ q53 _ q56 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q55)) q57) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run (q55.run i)))
          (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q3 q5) q55) :); let q95 := (q53 * q94 :); have q96 := (@HMatrix.instSubEl._proof_1 q48 q48 (Subtype q9) AddSubgroupClass.sub q92 q95 :);
          have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F none P a) _ q91 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q48 _ (fun i => (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) :) q70 (Transfer.Prog.rep_readType _ q36 _ _ q69) :);
          have q99 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q52 q72 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q21 Transfer.Prog.empty q48) q48) q92 ((fun i => ⟨⟨PUnit.unit, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2
          (q5.run (q55.run i))) * q41))⟩, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))) q98 q97 :); have q100 := (@HMatrix.mul._proof_1 q48 q48 q48 (Subtype q9) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q53 q94 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ q103 _
          (@Transfer.Prog.models_empty q55.stage) :); have q106 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q105 (FintObj q22) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q21 Transfer.Prog.empty q22) q37) idxFin ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q7⟩, Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => inferInstance) q65 q104 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q29) _ q61 :);
          have q109 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q105 (FintObj q32) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q21 Transfer.Prog.empty q32) q34) idxFin ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14)⟩, Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => inferInstance) q64 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q24) _ q60 :);
          have q111 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q34) _ idxFin _ (fun i => inferInstance) q109 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q37) _ idxFin _
          (fun i => inferInstance) q106 (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q111) :); have q113 := (@Transfer.Prog.models_push q55.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q105 (FintObj q39) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q21 Transfer.Prog.empty q39) q46) idxFin ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))⟩, Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i =>
          inferInstance) q69 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q112) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q43) _ q67 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q46) _ idxFin _ (fun i => inferInstance) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q48 _ (fun i => (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin
          (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) :) q98 (Transfer.Prog.rep_readType _ q36 _ _ q69) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q48) _ idxFin _ (fun i => inferInstance) q116 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q115) :); have q119 := (Transfer.Prog.models_push _ q118 q72 _ q53 _ q56 q117 q57 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
          (@rawMat._proof_1 u D s F none P q93) _ q91 :); have q121 := (@Transfer.Prog.models_push q55.stage (Sigma q118) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (Subtype q9)) q72 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) q118 q72 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q48) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q21 Transfer.Prog.empty q48) q48) q48) idxFin) q53) q94
          ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))⟩, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))⟩, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))⟩, inferInstance⟩, q56 i⟩ : (ShelfModel.Sample → Sigma q118)) :) (fun i => Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))) q119 q120 :); have q122 := (@Transfer.Prog.models_push q55.stage (Sigma q52) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (Subtype q9)) q72 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q52 q72
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q21 Transfer.Prog.empty q48) q48) q92) q95 ((fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2
          (q5.run (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩, (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩, Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy
          (Nat.cast (q2 (q5.run (q55.run i))) * q41))⟩ : (ShelfModel.Sample → Sigma q52)) :) (fun i => q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q41))) q99 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q121) :); let q123 := (q92 - q95 :); have q124 := (Transfer.Prog.models_push _ q88 q54 _ q123 _ (fun i => Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run
          (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41)) - q56 i * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q8)) (upDy (Nat.cast (q2 (q5.run (q55.run i))) * q41))) q91
          (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q122) :); have q125 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.1.2 * q8) ^ q14) × Fin (upDy (Nat.cast ρ.1.2 * q8))) × Fin (upDy
          (Nat.cast ρ.1.2 * q41))), ρ.2 x y ≠ 0 → upDy (Nat.cast ρ.1.2 * q8) + x.2.val ≤ x.1.2.2.val + y.2.val : (Sigma q88 → Prop)) :) _ _ q124 :); have q126 := (Transfer.tr_and (HTotal q53) (spill q123) _ _ q90 q125 :); (Transfer.tr_and
          (HTag q53 q85) _ _ _ q87 (Transfer.tr_and (sided q53) _ _ _ q89 q126) :) :); have q129 := (@Transfer.tr_ex q5.stage q54 (fun i => Matrix ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast
          (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q41))) ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * q41))) (Subtype q9) :) (fun B => HTag B q85 ∧ sided B ∧ HTotal B ∧ spill (q92 - B * q94)) ((fun i B => Tag B ((Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * q8)) + Nat.cast (upDy (Nat.cast (q2
          (q5.run i)) * q41))) * c) ∧ (∀ (x y : (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * q41))), B x y ≠ 0 → Raw.Edge x y) ∧ (∀ (x y : (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * q41))), B x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) ∧ ∀ (x y : (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast
          (q2 (q5.run i)) * q41))), (Raw.Table.forward q19 P a (upDy (Nat.cast (q2 (q5.run i)) * q8)) (upDy (Nat.cast (q2 (q5.run i)) * q41)) - B * Raw.Table.forward q19 P q93 (upDy (Nat.cast (q2 (q5.run i)) * q8)) (upDy (Nat.cast (q2
          (q5.run i)) * q41))) x y ≠ 0 → upDy (Nat.cast (q2 (q5.run i)) * q8) + x.2.val ≤ x.1.2.2.val + y.2.val : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast
          (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q41))) ((ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8) ^ q14) × Fin (upDy (Nat.cast (q2 (q5.run i)) * q8))) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * q41))) (Subtype q9) → Prop :)) :) (Transfer.Prog.rep_readType _ q52 _ _ q51) q128 :); have q131 := (Transfer.finish _ _ q129 (fun (q130 : ShelfModel.Sample) => q0 _ (q6 q130)) :);
          (Transfer.doneBase q5.stage _ q131 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q132 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q134 :)
        exact Transfer.doneClose _ _ q136); clear hj; intro capture hj)
    obtain ⟨B,htag,htot,herr⟩ := hj _
    exact ⟨B,htag,fun x y k => (htot x y k).1,fun x y k => (htot x y k).2,herr⟩
  right
  refine ⟨mount D.script (W.both none) B, W.both_on .., mount_pure,
    b₁.rat (W.coarse none c) _, W.sided_tri none b₂, ?_, ?_⟩
  · intro x y g h
    have k := W.both_ne none h
    rw [fl_apply,fl_apply]
    (suffices q0 : ∀ (capture : ℕ) (B : Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K), (∀ (x y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin
       (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), B x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val) → ∀ (capture_1 : Type) (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none)))) (x : capture_1) (capture_3 : Port capture_1 (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))))
       (y : capture_1), ¬B (capture_2.get x, capture_3.get x) (capture_2.get y, capture_3.get y) = 0 → (capture_2.get y).2.2.val + (capture_3.get x).val ≤ (capture_2.get x).2.2.val + (capture_3.get y).val from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q6 := GermKit.U.standard Type
        let q7 := fixed (ParamV.Grid u (ParamV.lvl u none))
        let q9 := ParamV.j u q4 s none
        have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
        let q14 := q9 ^ (u.dim + 1)
        let q17 := HFin q14
        let q19 := HFin q9
        let q22 := HPadV u.dim q9
        let q25 := StationV u q4 s none
        let q28 := ParamV.k u q4 s
        let q31 := ProbeV u q4 s
        have q40 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q41 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q40)
        have q42 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q41
        have q43 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q42
        let q49 := D.S
        let q68 := HP q49 q25
        let q69 := station W none
        let q86 := ProdObj q25 q31
        let q87 := hpGet q69
        let q88 := ieval q87 x
        let q89 := hpGet (probe W)
        let q90 := ieval q89 x
        let q91 := ipair q88 q90
        let q92 := ieval q87 y
        let q93 := ieval q89 y
        let q94 := ipair q92 q93
        have q95 := @HMatrix.entry._proof_1 q86 q86 ((ActDataV.script D).K) B q91 q94
        let q123 := Arr q49 q25
        let q129 := Arr q49 q31
        let q149 := ProdObj q17 q19
        let q150 := isnd q92
        let q151 := isnd q150
        let q152 := hval q151
        let q153 := hval q90
        let q167 := ProdObj q7 q149
        let q187 := isnd q88
        let q188 := isnd q187
        let q189 := hval q188
        let q190 := hval q93
        have q224 := fun (q1 : ShelfModel.Stage) => have q5 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u none)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u (ParamV.lvl u none))
          (@Transfer.Prog.models_empty q1) q5 :); have q222 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none))
          (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) q18
          (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q26 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (WheelIdx D s none) _ (fun i => (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (WheelIdx D s none) _ (fun i =>
          (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q34 q33 :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q35 :); have q220 := (fun (q37 : Reidx q1) (q38 : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2
          (q37.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run i)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin
          (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run i)) * (s * ParamV.L u ^ 2)))) ↥D.K :))
          (q39 : Rep q37.stage B q38) => have q44 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))), ρ.2 x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u
          (ParamV.lvl u none) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
          (ParamV.lvl u none) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _
          (@Transfer.Prog.models_push _ _ _ _ _ B _ q38 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q37)) q39) :); have q219 := (fun (q45 : Reidx q37.stage)
          (q46 : (∀ (i : ShelfModel.Sample) (x y : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run
          (q45.run i))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i))) * (s * ParamV.L u ^ 2)))), q38 (q45.run i) x y ≠ 0 → y.1.2.2.val + x.2.val ≤ x.1.2.2.val + y.2.val :)) =>
          have q51 := (@Transfer.tr_std q45.stage Type (ParamV.Grid u (ParamV.lvl u none)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u (ParamV.lvl u none))
          (@Transfer.Prog.models_empty q45.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q37.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx
          (Rep.reidx q3 q37) q45) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2
          (q37.run (q45.run i))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q45.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q37.run
          (q45.run i))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q45.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q55) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q45.stage) q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run i))) * ParamV.jScale u s none))) q58 (@Transfer.Prog.rep_readType _ _ _ _ _ q55) :);
          have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run
          (q45.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i))) * ParamV.jScale u s none)) :) q52 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :);
          have q217 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q45.stage q49 q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ q47 (@Transfer.Prog.models_empty q45.stage) q48 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q37.run (q45.run i))) * ParamV.jScale u s none)) :) q50 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q63 :); have q216 := (fun (q65 : Reidx q45.stage) (q66 : ((i : ShelfModel.Sample) → Port (q47
          (q65.run i)) (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run
          (q65.run i)))) * ParamV.jScale u s none))) :)) (q67 : Rep q65.stage q69 q66) => have q214 := (fun (q70 : Reidx q65.stage) (q71 : (i : ShelfModel.Sample) → q47 (q65.run (q70.run i))) (q72 : Rep q70.stage x q71) =>
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => q47 (q65.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q48 q65) q70) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx q3 q37) q45) q65) q70)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run i))))) * (s * ParamV.L u ^ 2)) :)
          (@Transfer.Prog.models_empty q70.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2
          (q37.run (q45.run (q65.run (q70.run i))))) * (s * ParamV.L u ^ 2))) :) q73 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q77 :); have q213 := (fun (q79 : Reidx q70.stage)
          (q80 : ((i : ShelfModel.Sample) → Port (q47 (q65.run (q70.run (q79.run i)))) (Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run i)))))) * (s * ParamV.L u ^ 2)))) :)) (q81 : Rep q79.stage (probe W) q80) =>
          have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q48 q65) q70) q79 :); have q116 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q38 q39 q45) q65) q70) q79 :); have q212 := (fun (q83 : Reidx q79.stage)
          (q84 : (i : ShelfModel.Sample) → q47 (q65.run (q70.run (q79.run (q83.run i))))) (q85 : Rep q83.stage y q84) => have q96 := (@Transfer.tr_std q83.stage Type (ParamV.Grid u (ParamV.lvl u none)) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u (ParamV.lvl u none)) (@Transfer.Prog.models_empty q83.stage) q96 :); have q98 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q37) q45) q65) q70) q79) q83 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i)))))))
          (@Transfer.Prog.models_empty q83.stage) q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _
          (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q83.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q83.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q101) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2
          (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q83.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _
          (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))) q104 (@Transfer.Prog.rep_readType _ _ _ _ _ q101) :); have q106 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none)) :) q97 q106 :);
          have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run
          (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none)) :)
          (@Transfer.Prog.models_empty q83.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q99) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2))) :) q109 q111 :);
          have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q86 _ (fun i => (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run
          (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))) × Fin (upDy
          (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q83.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q86 _
          (fun i => (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2))) :) q114 q113 :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q86 q86 (ActDataV.script D).K) _ B _ (fun i => q38 (q45.run (q65.run (q70.run (q79.run (q83.run i)))))) q115
          (Rep.reidx q116 q83) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => q47 (q65.run (q70.run (q79.run (q83.run i))))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q82 q83) :);
          have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none)) :) q118 q108 :); have q120 := (Rep.reidx
          (@Rep.reidx _ q68 _ q69 _ (@Rep.reidx _ q68 _ q69 q66 q67 q70) q79) q83 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q68 _ q69 _ (fun i => q66 (q70.run (q79.run (q83.run i)))) q119 q120 :);
          have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q25 q69) _ q121 :); have q124 := (@Transfer.Prog.models_push q83.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q123 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q49) q25) q87 ((fun i => ⟨⟨PUnit.unit, q47 (q65.run (q70.run (q79.run (q83.run i))))⟩, ParamV.Grid u
          (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q70.run (q79.run (q83.run i)))).get) q119 q122 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q49 _ x _ (fun i => q71 (q79.run (q83.run i))) q124 (Rep.reidx (Rep.reidx q72 q79) q83) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q25 q87 x) _ q125 :);
          have q127 := (@Transfer.Prog.models_push q83.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q25) q31) q88 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q70.run (q79.run (q83.run i)))).get (q71 (q79.run (q83.run i)))) q112 q126 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q31 (probe W)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ q31 _ _ q118 q111) (@Rep.reidx _ _ _ _ q80 q81 q83)) :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2))) :) q118 q111 :);
          have q131 := (@Transfer.Prog.models_push q83.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q129 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q49) q31) q89 ((fun i => ⟨⟨PUnit.unit, q47 (q65.run (q70.run (q79.run (q83.run i))))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q80 (q83.run i)).get) q130 q128 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ x _
          (fun i => q71 (q79.run (q83.run i))) q131 (Rep.reidx (Rep.reidx q72 q79) q83) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q31 q89 x) _ q132 :); have q134 := (@Transfer.Prog.models_push q83.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q88) q90 ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (q66 (q70.run (q79.run (q83.run i)))).get (q71 (q79.run (q83.run i)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q80
          (q83.run i)).get (q71 (q79.run (q83.run i)))) q127 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q25 q31 q88 q90) _ q134 :); have q136 := (@Transfer.Prog.models_push q83.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q86 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)
          (HMatrix q86 q86 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q86) q86) B) q91 ((fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u
          (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2
          (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))) × Fin
          (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩, q38 (q45.run (q65.run (q70.run (q79.run
          (q83.run i)))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) (fun i => ((q66 (q70.run (q79.run (q83.run i)))).get (q71 (q79.run (q83.run i))), (q80
          (q83.run i)).get (q71 (q79.run (q83.run i))))) q117 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ y _ q84 q124 q85 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q49 q25 q87 y) _ q137 :); have q139 := (@Transfer.Prog.models_push q83.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q92 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q70.run (q79.run (q83.run i)))).get (q84 i)) q112 q138 :);
          have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ y _ q84 q131 q85 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q31 q89 y) _ q140 :); have q142 := (@Transfer.Prog.models_push q83.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q92) q93 ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (q66 (q70.run (q79.run (q83.run i)))).get (q84 i)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q80 (q83.run i)).get
          (q84 i)) q139 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q25 q31 q92 q93) _ q142 :); have q144 := (@Transfer.Prog.models_push q83.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q86 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)
          (fun ρ => ρ.1.1.2) q86 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q86 q86 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q86) q86) B) q91) q94 ((fun i => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run
          (q79.run (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run
          (q65.run (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run
          (q83.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run i))))))) * (s * ParamV.L u ^ 2)))⟩, q38 (q45.run (q65.run (q70.run (q79.run (q83.run i)))))⟩, ((q66 (q70.run (q79.run (q83.run i)))).get (q71 (q79.run (q83.run i))), (q80 (q83.run i)).get (q71 (q79.run
          (q83.run i))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i => ((q66 (q70.run (q79.run (q83.run i)))).get (q84 i), (q80 (q83.run i)).get
          (q84 i))) q136 q143 :); have q145 := (@Transfer.tr_std q83.stage ((ActDataV.script D).K) 0 :); have q146 := (Transfer.tr_eq _ _ (HMatrix.entry B q91 q94) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q144) q145 :);
          have q210 := (fun (q147 : Reidx q83.stage) (q148 : ∀ (i : ShelfModel.Sample), ¬q38 (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))) ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q71 (q79.run (q83.run
          (q147.run i)))), (q80 (q83.run (q147.run i))).get (q71 (q79.run (q83.run (q147.run i))))) ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q84 (q147.run i)), (q80 (q83.run (q147.run i))).get (q84 (q147.run i))) = 0) =>
          have q154 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none))
          (@Transfer.Prog.models_empty q147.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q147.stage)
          (@Rep.reidx _ _ _ _ _ q98 q147))) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q147.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q14 _ _
          (@Transfer.Prog.models_empty q147.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q10 _ q154))) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
          (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none))) q155 (@Transfer.Prog.rep_readType _ _ _ _ _ q154) :); have q157 := (@Transfer.tr_std q147.stage Type (ParamV.Grid u (ParamV.lvl u none)) :);
          have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u (ParamV.lvl u none)) (@Transfer.Prog.models_empty q147.stage) q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run
          (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none)) :) q158 (@Transfer.Prog.rep_readType _ _ _ _ _ q156) :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q159 :);
          have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => q47 (q65.run (q70.run (q79.run (q83.run (q147.run i)))))) (@Transfer.Prog.models_empty q147.stage) (@Rep.reidx _ q6 _ _ _ (Rep.reidx q82 q83) q147) :);
          have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none)) :) q161 q160 :);
          have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q25 q69) _ (@Transfer.Prog.models_push _ _ _ q68 _ q69 _ _ q162 (@Rep.reidx _ q68 _ q69 _ q120 q147)) :); have q164 := (@Transfer.Prog.models_push q147.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q123 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q49) q25) q87 ((fun i =>
          ⟨⟨PUnit.unit, q47 (q65.run (q70.run (q79.run (q83.run (q147.run i)))))⟩, ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q70.run (q79.run (q83.run (q147.run i))))).get) q162 q163 :);
          have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ y _ (fun i => q84 (q147.run i)) q164 (@Rep.reidx _ _ _ y q84 q85 q147) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q49 q25 q87 y) _ q165 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q149 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none)) :) q158
          (@Transfer.Prog.rep_readType _ _ _ _ _ q156) :); have q169 := (@Transfer.Prog.models_push q147.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q167 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q149) q92 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none)⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q84 (q147.run i))) q168 q166 :);
          have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q7 q149 q92) _ q169 :); have q171 := (@Transfer.Prog.models_push q147.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q149 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q17) q19) q150 ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q84 (q147.run i))).2) q156 q170 :);
          have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q17 q19 q150) _ q171 :); have q173 := (@Transfer.Prog.models_push q147.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty q9) q151 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none)⟩) (fun i => ((q66 (q70.run (q79.run (q83.run
          (q147.run i))))).get (q84 (q147.run i))).2.2) q154 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 q151) _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q152 _ (fun i =>
          ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q84 (q147.run i))).2.2.val) (@Transfer.Prog.models_empty q147.stage) q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast
          (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q147.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q147.stage) (@Rep.reidx _ _ _ _ _ q98 q147))) :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q31 (probe W)) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ q31 _ _ q161 (@Transfer.Prog.rep_readType _ _ _ _ _ q176)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q80 q81 q83) q147)) :);
          have q178 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * (s * ParamV.L u ^ 2))) :) q161
          (@Transfer.Prog.rep_readType _ _ _ _ _ q176) :); have q179 := (@Transfer.Prog.models_push q147.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q129 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q49) q31) q89 ((fun i => ⟨⟨PUnit.unit, q47 (q65.run (q70.run (q79.run (q83.run (q147.run i)))))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run
          (q79.run (q83.run (q147.run i)))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q80 (q83.run (q147.run i))).get) q178 q177 :); have q180 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q49 _ x _ (fun i => q71 (q79.run (q83.run (q147.run i)))) q179 (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q72 q79) q83) q147) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q49 q31 q89 x) _ q180 :); have q182 := (@Transfer.Prog.models_push q147.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q28) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q28) q90
          ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q80 (q83.run
          (q147.run i))).get (q71 (q79.run (q83.run (q147.run i))))) q176 q181 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q28 q90) _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q153 _
          (fun i => ((q80 (q83.run (q147.run i))).get (q71 (q79.run (q83.run (q147.run i))))).val) q175 q183 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q152 q153) _ q184 :);
          have q186 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q152 + q153) _ (fun i => ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q84 (q147.run i))).2.2.val + ((q80 (q83.run (q147.run i))).get (q71 (q79.run
          (q83.run (q147.run i))))).val) (@Transfer.Prog.models_empty q147.stage) q185 :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q25 q87 x) _ (@Transfer.Prog.models_push _ _ _ q49 _ x _ _ q164
          (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q72 q79) q83) q147)) :); have q192 := (@Transfer.Prog.models_push q147.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q167 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q149) q88 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u none)⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run
          (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q71 (q79.run (q83.run (q147.run i))))) q168 q191 :);
          have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q7 q149 q88) _ q192 :); have q194 := (@Transfer.Prog.models_push q147.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q149 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q17) q19) q187 ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run
          (q147.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q71 (q79.run (q83.run
          (q147.run i))))).2) q156 q193 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q17 q19 q187) _ q194 :); have q196 := (@Transfer.Prog.models_push q147.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q19
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) q188 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * ParamV.jScale u s none)⟩)
          (fun i => ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q71 (q79.run (q83.run (q147.run i))))).2.2) q154 q195 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 q188) _ q196 :);
          have q198 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q189 _ (fun i => ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q71 (q79.run (q83.run (q147.run i))))).2.2.val)
          (@Transfer.Prog.models_empty q147.stage) q197 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q31 q89 y) _ (@Transfer.Prog.models_push _ _ _ q49 _ y _ _ q179 (@Rep.reidx _ _ _ y q84 q85 q147)) :);
          have q200 := (@Transfer.Prog.models_push q147.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q28) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q28) q93 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2
          (q37.run (q45.run (q65.run (q70.run (q79.run (q83.run (q147.run i)))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q80 (q83.run (q147.run i))).get (q84 (q147.run i))) q176 q199 :);
          have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q28 q93) _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q190 _ (fun i => ((q80 (q83.run (q147.run i))).get (q84
          (q147.run i))).val) q198 q201 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q189 q190) _ q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q189 + q190) _ (fun i =>
          ((q66 (q70.run (q79.run (q83.run (q147.run i))))).get (q71 (q79.run (q83.run (q147.run i))))).2.2.val + ((q80 (q83.run (q147.run i))).get (q84 (q147.run i))).val) q186 q203 :); have q205 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q204 :); have q208 := (fun (q206 : ShelfModel.Sample) => have q207 := (q46 (q65.run (q70.run (q79.run (q83.run (q147.run q206))))) :); (q0 _ _ q207 _ _ _ _ _ (q148 q206) :) :); (Transfer.doneBase q147.stage _
          (Transfer.finish _ _ q205 q208) :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q146) q210 :) :); (Transfer.discharge _ _ _ _ _ q82 q212 :) :); (Transfer.discharge _ _ (HP q49 q31) _ _ q78 q213 :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q48 q65) q214 :) :); (Transfer.discharge _ _ q68 _ _ q64 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage (Type 1) Type) q217 :) :);
          (Transfer.dischargeProof _ _ _ b₃ _ q44 q219 :) :); (Transfer.discharge _ _ (LeafOp D s none) _ _ q36 q220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q222 :)
        exact Transfer.doneClose _ _ q224); clear B b₁ b₂ b₃ b₄ x y h k; intro capture B b₃ capture capture x capture y k)
    exact b₃ _ _ k
  · rw [← turn_raw, ← turn_raw, ← W.sided_turn l S none b₂, ← map_mul, ← map_sub]
    apply turn_overflow
    rw [raw_mount, raw_mount, ← map_mul, ← map_sub]
    intro x y g k
    have ne := W.both_ne none k
    rw [fl_apply]
    (suffices q0 : ∀ (capture : ℕ), ∀ (x26 : Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K), (∀ (x27 : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin
       (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), ∀ (x28 : (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin
       (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), (@Ne ↥D.K (@HSub.hSub (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) _ (Raw.Table.forward (F.table none) P a (upDy (Nat.cast capture * ParamV.jScale u s none)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) (@HMul.hMul (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K (@inferInstance (Fintype ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))) (@instFintypeProd
       (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))
       (@inferInstance (Fintype (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none)))) (@instFintypeProd (ParamV.Grid u
       (ParamV.lvl u none)) (Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) inferInstance (@inferInstance (Fintype (Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none)))) (@instFintypeProd (Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1))) (Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) inferInstance inferInstance)))) inferInstance)) _ _) x26 (Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast capture * ParamV.jScale u s none)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))))) x27 x28) (@OfNat.ofNat ↥D.K (nat_lit 0) (@Zero.toOfNat0 ↥D.K (@ZeroMemClass.zero Amb ℂ _ _ HTotal._proof_1 D.K)))) → upDy
       (Nat.cast capture * ParamV.jScale u s none) + x27.2.val ≤ x27.1.2.2.val + x28.2.val) → ∀ (x28 : Type), ∀ (x29 : Port x28 (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none)))), ∀ (x30 : x28), ∀ (x31 : Port x28 (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))), ∀ (x32 : x28), (@Not (@Eq ((ActDataV.script D).K) (@HSub.hSub (Matrix ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K)
       (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))
       ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))
       (ActDataV.script D).K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (@instHSub (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (@Matrix.sub ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ActDataV.script D).K) (@SubNegMonoid.toSub
       ((ActDataV.script D).K) (@AddGroup.toSubNegMonoid ((ActDataV.script D).K) (@AddCommGroup.toAddGroup ((ActDataV.script D).K) _))))) (Raw.Table.forward (F.table none) P a (upDy (Nat.cast capture * ParamV.jScale u s none)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) (@HMul.hMul (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K) (Matrix ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
       (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (ActDataV.script D).K)
       (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ActDataV.script D).K) (@inferInstance (Fintype ((ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))) (@instFintypeProd (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none))) (Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (@inferInstance (Fintype (ParamV.Grid u (ParamV.lvl u none) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none)))) (@instFintypeProd (ParamV.Grid u (ParamV.lvl u none)) (Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s none))) inferInstance (@inferInstance (Fintype (Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s none)))) (@instFintypeProd (Fin (upDy (Nat.cast capture * ParamV.jScale u s none) ^ (u.dim + 1))) (Fin (upDy
       (Nat.cast capture * ParamV.jScale u s none))) inferInstance inferInstance)))) inferInstance)) _ _) x26 (Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast capture * ParamV.jScale u s none)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))))) (x29.get x30, x31.get x30) (x29.get x32, x31.get x32)) 0)) → upDy (Nat.cast capture * ParamV.jScale u s none) + (x31.get x30).val ≤ (x29.get x30).2.2.val + (x31.get x32).val from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q5 := ParamV.lvl u none
        let q6 := GermKit.U.standard Type
        let q7 := fixed (ParamV.Grid u q5)
        let q9 := ParamV.j u q4 s none
        have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
        let q14 := q9 ^ (u.dim + 1)
        let q17 := HFin q14
        let q19 := HFin q9
        let q22 := HPadV u.dim q9
        let q25 := StationV u q4 s none
        let q28 := ParamV.k u q4 s
        let q31 := ProbeV u q4 s
        let q34 := WheelIdx D s none
        have q42 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q43 := @SubringClass.addSubgroupClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q42)
        let q44 := HMatrix q34 q34 ↥D.K
        let q45 : (Obj.El q44) := rawMat F none P a
        have q46 := ParamV.instNeZeroNatLvl u none
        have q47 := @ActDataV.nf u D
        have q48 := @ActDataV.gal u D
        let q49 : (Obj.El q44) := rawMat F none P (Raw.Factory.quiet F none)
        let q50 := B * q49
        have q51 := @HMatrix.instSubEl._proof_1 q34 q34 ↥D.K AddSubgroupClass.sub q45 q50
        have q73 := @HMatrix.mul._proof_1 q34 q34 q34 ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj B q49
        have q74 := @instHIdxProdObj._proof_1 q25 q31 instHIdxProdObj (instHIdxHFin q28)
        have q75 := @instHIdxProdObj._proof_1 q7 q22 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q5)) instHIdxProdObj
        have q76 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q5) GridV.instFintype
        have q79 := @instHIdxProdObj._proof_1 q17 q19 (instHIdxHFin q14) (instHIdxHFin q9)
        let q84 := FintObj q22
        let q86 := FintObj q25
        have q93 := @rawMat._proof_1 u D s F none P (Raw.Factory.quiet F none)
        have q98 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q42)
        have q99 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q98
        have q100 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q99
        let q106 := D.S
        let q123 := HP q106 q25
        let q124 := station W none
        let q139 := HP q106 q31
        let q144 := ProdObj q25 q31
        let q145 := HMatrix q144 q144 (ActDataV.script D).K
        let q146 := B * q49
        let q147 := q45 - q146
        let q148 := hpGet q124
        let q149 := ieval q148 x
        let q150 := hpGet (probe W)
        let q151 := ieval q150 x
        let q152 := ipair q149 q151
        let q153 := ieval q148 y
        let q154 := ieval q150 y
        let q155 := ipair q153 q154
        have q156 := @HMatrix.entry._proof_1 q144 q144 ((ActDataV.script D).K) q147 q152 q155
        have q176 := @HMatrix.instSubEl._proof_1 q144 q144 ((ActDataV.script D).K) ((IntermediateField.toField D.K).toDivisionRing.toAddCommGroup.toSub) q45 q146
        have q179 := @HMatrix.mul._proof_1 q144 q144 q144 ((ActDataV.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj B q49
        let q198 := Arr q106 q25
        let q204 := Arr q106 q31
        let q224 := hval q151
        let q241 := ProdObj q17 q19
        let q242 := isnd q149
        let q243 := isnd q242
        let q244 := hval q243
        let q245 := hval q154
        have q290 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u q5)) :);
          have q288 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q1) q12 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :);
          have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) q18 (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i =>
          ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q1) q24 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :)
          (@Transfer.Prog.models_empty q1) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast
          (q2 i) * (s * ParamV.L u ^ 2))) :) q26 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => (ParamV.Grid u q5 × Fin
          (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q33 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s none))) × Fin
          (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q35 q33 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q36 :); have q286 := (fun (q38 : Reidx q1) (q39 : ((i : ShelfModel.Sample) → Matrix
          ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))))
          ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2)))) ↥D.K :)) (q40 : Rep q38.stage B q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q38.run i)) (@Transfer.Prog.models_empty q38.stage)
          (Rep.reidx q3 q38) :); have q52 := (@Transfer.tr_std q38.stage Type (ParamV.Grid u q5) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5)
          (@Transfer.Prog.models_empty q38.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ q10 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q9 _ _ (@Transfer.Prog.models_empty q38.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q3 q38)))) :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q38.stage) q54 :);
          have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q38.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q3 q38))) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy
          (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) q57 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin
          (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none)) :) q53 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q38.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q3 q38))) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy
          (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))) :) q64 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i =>
          (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q38.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q34 _ (fun i => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))) :) q69 q68 :);
          have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F none P a) _ q41 :); have q72 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q44
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q34) q34) q45 ((fun i => ⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none)) (upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2))) :) q70 q71 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ q76 _ (@Transfer.Prog.models_empty q38.stage) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q7) _ idxFin _ (fun i => inferInstance) q62 q77 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q14) _ q55 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q17) _ idxFin _ (fun i => inferInstance) q60 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q9) _ q58 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q19) _ idxFin _ (fun i => inferInstance) q81 q82 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q84 _ idxFin _ (fun i => inferInstance) q78 (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q83) :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q86 _ idxFin _ (fun i => inferInstance) q67 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q85) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 q28) _ q65 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q31) _ idxFin _ (fun i => inferInstance) q87 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q34 _ (fun i => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2))) :) q70 q68 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q34) _ idxFin _ (fun i => inferInstance) q90 (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q89) :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q44 _ B _ q39 q91 q40 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q41 :); have q95 := (@Transfer.Prog.models_push q38.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q44 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q44 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q34)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q34) q34) q34) idxFin) B) q49 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2
          (q38.run i)) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, q39 i⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K)) :) (fun i => Raw.Table.forward
          (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))) :) q92 q94 :); have q96 := (@Transfer.Prog.models_push q38.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ↥D.K) q44 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q44 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q34) q34) q45) q50 ((fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table none) P a (upDy
          (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K)) :) (fun i =>
          q39 i * Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))) :) q72
          (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q95) :); have q97 := (Transfer.Prog.models_push _ ((fun ρ => Matrix ((ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) (LeafOp D s none) _ (q45 - q50) _ (fun i => Raw.Table.forward (F.table none) P a (upDy (Nat.cast
          (q2 (q38.run i)) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))) - q39 i * Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2
          (q38.run i)) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2))) :) q41 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q96) :); have q101 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
          ∀ (x y : (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))), ρ.2 x y ≠ 0 → upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s none) + x.2.val ≤ x.1.2.2.val + y.2.val : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s none))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ q97 :); have q285 := (fun (q102 : Reidx q38.stage) (q103 : (∀ (i : ShelfModel.Sample)
          (x y : (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none))) × Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))), HSub.hSub (α := Matrix ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat
          (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q5 × Fin (upDy (Nat.cast
          (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run
          (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run
          (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (HMul.hMul (α := Matrix ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run
          (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run
          (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (q39 (q102.run i)) (Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none)) (upDy
          (Nat.cast (q2 (q38.run (q102.run i))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) x y ≠ OfNat.ofNat (nat_lit 0) → upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) + x.2.val ≤ x.1.2.2.val + y.2.val :)) =>
          have q108 := (@Transfer.tr_std q102.stage Type (ParamV.Grid u q5) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q102.stage) q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q102.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q38) q102))) :);
          have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q102.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q110) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2
          (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q102.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run
          (q102.run i))) * ParamV.jScale u s none))) q113 (@Transfer.Prog.rep_readType _ _ _ _ _ q110) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none)) :) q109 q115 :);
          have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q283 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q102.stage q106 q104) => have q107 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q106 _ q104 (@Transfer.Prog.models_empty q102.stage) q105 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run
          (q102.run i))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run i))) * ParamV.jScale u s none)) :) q107 q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Port ρ.1.2 ρ.2) _ _ q118 :); have q282 := (fun (q120 : Reidx q102.stage) (q121 : ((i : ShelfModel.Sample) → Port (q104 (q120.run i)) (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run i)))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run i)))) * ParamV.jScale u s none))) :)) (q122 : Rep q120.stage q124 q121) => have q129 := (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q38) q102) q120 :); have q280 := (fun (q125 : Reidx q120.stage) (q126 : (i : ShelfModel.Sample) → q104 (q120.run (q125.run i))) (q127 : Rep q125.stage x q126) => have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q106 _ (fun i => q104 (q120.run (q125.run i))) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx (Rep.reidx q105 q120) q125) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
          (q38.run (q102.run (q120.run (q125.run i))))) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx q129 q125) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q130 :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run i))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q125.stage) q131 :);
          have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run
          (q125.run i))))) * (s * ParamV.L u ^ 2))) :) q128 q133 :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q134 :); have q279 := (fun (q136 : Reidx q125.stage) (q137 : ((i : ShelfModel.Sample) → Port (q104
          (q120.run (q125.run (q136.run i)))) (Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run i)))))) * (s * ParamV.L u ^ 2)))) :)) (q138 : Rep q136.stage (probe W) q137) => have q140 := (Rep.reidx (Rep.reidx
          (Rep.reidx q105 q120) q125) q136 :); have q187 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q39 q40 q102) q120) q125) q136 :); have q278 := (fun (q141 : Reidx q136.stage)
          (q142 : (i : ShelfModel.Sample) → q104 (q120.run (q125.run (q136.run (q141.run i))))) (q143 : Rep q141.stage y q142) => have q157 := (@Transfer.tr_std q141.stage Type (ParamV.Grid u q5) :);
          have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q141.stage) q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (ParamV.jScale u s none)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q141.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q129 q125) q136) q141)) :);
          have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))
          (@Transfer.Prog.models_empty q141.stage) q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q141.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q160) :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q161 :);
          have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q141.stage) q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none))) q163 (@Transfer.Prog.rep_readType _ _ _ _ _ q160) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run
          (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none)) :) q158 q165 :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _
          (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run
          (q136.run (q141.run i))))))) * ParamV.jScale u s none)) :) (@Transfer.Prog.models_empty q141.stage) q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q141.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q129 q125) q136) q141)) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _
          (fun i => upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q141.stage) q169 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q168 q171 :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q144 _ (fun i =>
          (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q141.stage) q173 :);
          have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q144 _ (fun i => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q174 q173 :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F none P a) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q141.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q129 q125) q136) q141)) :); have q178 := (@Transfer.Prog.models_push q141.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q145 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q144) q144) q45 ((fun i =>
          ⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run
          (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast
          (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :)
          (fun i => Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q175 q177 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ q79 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q164
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (instHIdxHFin._proof_1 q14) _ q161)) (@Transfer.Prog.rep_read _ _ _ _ _ _ (instHIdxHFin._proof_1 q9) _ q160)) :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q7) _ idxFin _ (fun i => inferInstance) q166 (@Transfer.Prog.rep_read _ (PUnit.{1}) _ _ _ _ q76 _ (@Transfer.Prog.models_empty q141.stage)) :); have q182 := (Transfer.Prog.models_push _ (fun ρ =>
          Fintype ρ.1.2) q84 _ idxFin _ (fun i => inferInstance) q181 q180 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) q86 _ idxFin _ (fun i => inferInstance) q172 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q182) :);
          have q184 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q31) _ idxFin _ (fun i => inferInstance) q183 (@Transfer.Prog.rep_read _ _ _ _ _ _ (instHIdxHFin._proof_1 q28) _ q170) :);
          have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q144 _ (fun i => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q175 q173 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q144) _ idxFin _ (fun i => inferInstance) q185
          (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q184) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q145 _ B _ (fun i => q39 (q102.run (q120.run (q125.run (q136.run
          (q141.run i)))))) q186 (Rep.reidx q187 q141) :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ q93 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q141.stage) (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (Rep.reidx q129 q125) q136) q141)) :); have q190 := (@Transfer.Prog.models_push q141.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
          (ActDataV.script D).K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q145 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
          (ActDataV.script D).K) q145 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q144) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q144) q144) q144) idxFin) B) q49 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, q39 (q102.run (q120.run (q125.run (q136.run
          (q141.run i)))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K)) :) (fun i => Raw.Table.forward (F.table none) P
          (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q188 q189 :); have q191 := (@Transfer.Prog.models_push q141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2
          (ActDataV.script D).K) q145 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q145 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q144) q144) q45) q146 ((fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :)
          (fun i => q39 (q102.run (q120.run (q125.run (q136.run (q141.run i))))) * Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q178 (Transfer.Prog.rep_read _ _ _ _ _ q179 _ q190) :);
          have q192 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q145 _ q147 _ (fun i => Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) - q39 (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))) * Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run
          (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q175 (Transfer.Prog.rep_read _ _ _ _ _ q176 _ q191) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q106 _ (fun i => q104
          (q120.run (q125.run (q136.run (q141.run i))))) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx q140 q141) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none)) :) q193 q167 :); have q195 := (Rep.reidx (@Rep.reidx _ q123 _ q124 _ (@Rep.reidx _ q123 _ q124 q121 q122 q125) q136) q141 :); have q196 := (Transfer.Prog.models_push _ (fun ρ =>
          Port ρ.1.2 ρ.2) q123 _ q124 _ (fun i => q121 (q125.run (q136.run (q141.run i)))) q194 q195 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q106 q25 q124) _ q196 :);
          have q199 := (@Transfer.Prog.models_push q141.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q198 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q106) q25) q148 ((fun i => ⟨⟨PUnit.unit, q104 (q120.run (q125.run (q136.run (q141.run i))))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q121 (q125.run (q136.run (q141.run i)))).get) q194 q197 :); have q200 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q106 _ x _ (fun i => q126 (q136.run (q141.run i))) q199 (Rep.reidx (Rep.reidx q127 q136) q141) :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q106 q25 q148 x) _ q200 :);
          have q202 := (@Transfer.Prog.models_push q141.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q25) q31) q149 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q121 (q125.run (q136.run (q141.run i)))).get (q126 (q136.run (q141.run i)))) q172 q201 :);
          have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q106 q31 (probe W)) _ (@Transfer.Prog.models_push _ _ _ q139 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ q31 _ _ q193 q171)
          (@Rep.reidx _ q139 _ _ q137 q138 q141)) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * (s * ParamV.L u ^ 2))) :) q193 q171 :); have q206 := (@Transfer.Prog.models_push q141.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q204 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q106) q31) q150 ((fun i => ⟨⟨PUnit.unit, q104 (q120.run (q125.run (q136.run (q141.run i))))⟩, Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q137 (q141.run i)).get) q205 q203 :); have q207 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q106 _ x _ (fun i => q126 (q136.run (q141.run i))) q206 (Rep.reidx (Rep.reidx q127 q136) q141) :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q106 q31 q150 x) _ q207 :);
          have q209 := (@Transfer.Prog.models_push q141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q149) q151 ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (q121 (q125.run (q136.run (q141.run i)))).get (q126 (q136.run
          (q141.run i)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q137 (q141.run i)).get (q126 (q136.run (q141.run i)))) q202 q208 :); have q210 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 q25 q31 q149 q151) _ q209 :); have q211 := (@Transfer.Prog.models_push q141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q144 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q145 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q144) q144) q147) q152 ((fun i => ⟨⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) - q39 (q102.run (q120.run (q125.run (q136.run (q141.run i))))) * Raw.Table.forward (F.table none) P
          (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) (fun i => ((q121 (q125.run (q136.run (q141.run i)))).get (q126 (q136.run
          (q141.run i))), (q137 (q141.run i)).get (q126 (q136.run (q141.run i))))) q192 q210 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q106 _ y _ q142 q199 q143 :); have q213 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q106 q25 q148 y) _ q212 :); have q214 := (@Transfer.Prog.models_push q141.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q153 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q121 (q125.run (q136.run (q141.run i)))).get (q142 i)) q172 q213 :);
          have q215 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q106 _ y _ q142 q206 q143 :); have q216 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q106 q31 q150 y) _ q215 :);
          have q217 := (@Transfer.Prog.models_push q141.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q153) q154 ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))⟩, Fin (upDy
          (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (q121 (q125.run (q136.run (q141.run i)))).get
          (q142 i)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q137 (q141.run i)).get (q142 i)) q214 q216 :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ipair._proof_1 q25 q31 q153 q154) _ q217 :); have q219 := (@Transfer.Prog.models_push q141.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q144
          (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q144 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2
          (ActDataV.script D).K) q145 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q144) q144) q147) q152) q155 ((fun i =>
          ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run
          (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q5 × Fin (upDy (Nat.cast
          (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run i))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2
          (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2))) - q39 (q102.run
          (q120.run (q125.run (q136.run (q141.run i))))) * Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * ParamV.jScale u s none))
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run i))))))) * (s * ParamV.L u ^ 2)))⟩, ((q121 (q125.run (q136.run (q141.run i)))).get (q126 (q136.run (q141.run i))), (q137 (q141.run i)).get (q126
          (q136.run (q141.run i))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i => ((q121 (q125.run (q136.run (q141.run i)))).get (q142 i), (q137
          (q141.run i)).get (q142 i))) q211 q218 :); have q220 := (@Transfer.tr_std q141.stage ((ActDataV.script D).K) 0 :); have q221 := (Transfer.tr_eq _ _ (HMatrix.entry q147 q152 q155) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q156 _ q219) q220 :); have q276 := (fun (q222 : Reidx q141.stage) (q223 : (∀ (i : ShelfModel.Sample), ¬HSub.hSub (α := Matrix ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q5 × Fin
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run
          (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
          (ActDataV.script D).K) (Raw.Table.forward (F.table none) P a (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (HMul.hMul (α := Matrix ((ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q5 × Fin
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run
          (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none))) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
          (ActDataV.script D).K) (q39 (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i))))))) (Raw.Table.forward (F.table none) P (Raw.Factory.quiet F none) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run
          (q141.run (q222.run i)))))))) * ParamV.jScale u s none)) (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) (Port.get (q121 (q125.run
          (q136.run (q141.run (q222.run i))))) (q126 (q136.run (q141.run (q222.run i)))), Port.get (q137 (q141.run (q222.run i))) (q126 (q136.run (q141.run (q222.run i))))) (Port.get (q121 (q125.run (q136.run (q141.run (q222.run i)))))
          (q142 (q222.run i)), Port.get (q137 (q141.run (q222.run i))) (q142 (q222.run i))) = OfNat.ofNat (nat_lit 0) :)) => have q225 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q38.run (q102.run (q120.run
          (q125.run (q136.run (q141.run (q222.run i)))))))) (@Transfer.Prog.models_empty q222.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q129 q125) q136) q141) q222) :);
          have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s none)) _ q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none)) (@Transfer.Prog.models_empty q222.stage) q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q106 _ (fun i => q104
          (q120.run (q125.run (q136.run (q141.run (q222.run i)))))) (@Transfer.Prog.models_empty q222.stage) (@Rep.reidx _ q6 _ _ _ (Rep.reidx q140 q141) q222) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _
          (fun i => upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q222.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q225) :); have q230 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast
          (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ 2))) :) q228 q230 :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q106 q31 (probe W)) _
          (@Transfer.Prog.models_push _ _ _ q139 _ _ _ _ q231 (@Rep.reidx _ q139 _ _ _ (@Rep.reidx _ q139 _ _ q137 q138 q141) q222)) :); have q233 := (@Transfer.Prog.models_push q222.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) q204 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q106) q31) q150 ((fun i => ⟨⟨PUnit.unit, q104 (q120.run (q125.run (q136.run
          (q141.run (q222.run i)))))⟩, Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :)
          (fun i => (q137 (q141.run (q222.run i))).get) q231 q232 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q106 _ x _ (fun i => q126 (q136.run (q141.run (q222.run i)))) q233 (@Rep.reidx _ _ _ x _ (Rep.reidx
          (Rep.reidx q127 q136) q141) q222) :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q106 q31 q150 x) _ q234 :); have q236 := (@Transfer.Prog.models_push q222.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
          (HFin q28) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q28) q151 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q137 (q141.run (q222.run i))).get (q126 (q136.run (q141.run (q222.run i))))) q229 q235 :);
          have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q28 q151) _ q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q224 _ (fun i => ((q137 (q141.run (q222.run i))).get (q126 (q136.run (q141.run
          (q222.run i))))).val) q227 q237 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q9 q224) _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 + q224) _ (fun i =>
          upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) + ((q137 (q141.run (q222.run i))).get (q126 (q136.run (q141.run (q222.run i))))).val)
          (@Transfer.Prog.models_empty q222.stage) q239 :); have q246 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q222.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q14 _ _
          (@Transfer.Prog.models_empty q222.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q10 _ q227))) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run
          (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none))) q246 (@Transfer.Prog.rep_readType _ _ _ _ _ q227) :); have q248 := (@Transfer.tr_std q222.stage Type (ParamV.Grid u q5) :);
          have q249 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q222.stage) q248 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin
          (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none)) :) q249 (@Transfer.Prog.rep_readType _ _ _ _ _ q247) :); have q251 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q250 :); have q252 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q25 _ (fun i => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none)) :) q228 q251 :); have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q106 q25 q124) _
          (@Transfer.Prog.models_push _ _ _ q123 _ q124 _ _ q252 (@Rep.reidx _ q123 _ q124 _ q195 q222)) :); have q254 := (@Transfer.Prog.models_push q222.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q198
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q106) q25) q148 ((fun i => ⟨⟨PUnit.unit, q104 (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run
          (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q121 (q125.run (q136.run (q141.run
          (q222.run i))))).get) q252 q253 :); have q255 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q106 _ x _ (fun i => q126 (q136.run (q141.run (q222.run i)))) q254 (@Rep.reidx _ _ _ x _ (Rep.reidx
          (Rep.reidx q127 q136) q141) q222) :); have q256 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q106 q25 q148 x) _ q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q241 _ (fun i => Fin (upDy (Nat.cast
          (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none)) :) q249 (@Transfer.Prog.rep_readType _ _ _ _ _ q247) :); have q258 := (@Transfer.Prog.models_push q222.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
          (ProdObj q7 q241) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q241) q149 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q5⟩, Fin (upDy (Nat.cast
          (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q121 (q125.run (q136.run (q141.run (q222.run i))))).get (q126 (q136.run (q141.run
          (q222.run i))))) q257 q256 :); have q259 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q7 q241 q149) _ q258 :); have q260 := (@Transfer.Prog.models_push q222.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 × ρ.2) q241 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q17) q19) q242 ((fun i => ⟨⟨PUnit.unit, Fin (upDy (Nat.cast (q2 (q38.run
          (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none) ^ (u.dim + 1))⟩, Fin (upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run
          (q222.run i)))))))) * ParamV.jScale u s none))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => ((q121 (q125.run (q136.run (q141.run (q222.run i))))).get (q126 (q136.run (q141.run
          (q222.run i))))).2) q247 q259 :); have q261 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 q17 q19 q242) _ q260 :); have q262 := (@Transfer.Prog.models_push q222.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q19
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) q243 (fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * ParamV.jScale u s none)⟩)
          (fun i => ((q121 (q125.run (q136.run (q141.run (q222.run i))))).get (q126 (q136.run (q141.run (q222.run i))))).2.2) q227 q261 :); have q263 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 q243) _ q262 :);
          have q264 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q244 _ (fun i => ((q121 (q125.run (q136.run (q141.run (q222.run i))))).get (q126 (q136.run (q141.run (q222.run i))))).2.2.val)
          (@Transfer.Prog.models_empty q222.stage) q263 :); have q265 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q106 q31 q150 y) _ (@Transfer.Prog.models_push _ _ _ q106 _ y _ _ q233 (@Rep.reidx _ _ _ y q142 q143 q222)) :);
          have q266 := (@Transfer.Prog.models_push q222.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q28) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q28) q154 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2
          (q38.run (q102.run (q120.run (q125.run (q136.run (q141.run (q222.run i)))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q137 (q141.run (q222.run i))).get (q142
          (q222.run i))) q229 q265 :); have q267 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q28 q154) _ q266 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q245 _ (fun i => ((q137 (q141.run
          (q222.run i))).get (q142 (q222.run i))).val) q264 q267 :); have q269 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q244 q245) _ q268 :); have q270 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (q244 + q245) _ (fun i => ((q121 (q125.run (q136.run (q141.run (q222.run i))))).get (q126 (q136.run (q141.run (q222.run i))))).2.2.val + ((q137 (q141.run (q222.run i))).get (q142 (q222.run i))).val) q240 q269 :);
          have q271 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q270 :); have q274 := (fun (q272 : ShelfModel.Sample) => have q273 := (q103 (q120.run (q125.run (q136.run (q141.run (q222.run q272))))) :);
          (q0 _ _ q273 _ _ _ _ _ (q223 q272) :) :); (Transfer.doneBase q222.stage _ (Transfer.finish _ _ q271 q274) :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_not _ _ q221) q276 :) :);
          (Transfer.discharge _ _ _ _ _ q140 q278 :) :); (Transfer.discharge _ _ q139 _ _ q135 q279 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q105 q120) q280 :) :); (Transfer.discharge _ _ q123 _ _ q119 q282 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage (Type 1) Type) q283 :) :); (Transfer.dischargeProof _ _ _ b₄ _ q101 q285 :) :); (Transfer.discharge _ _ (LeafOp D s none) _ _ q37 q286 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q288 :)
        exact Transfer.doneClose _ _ q290); clear B b₁ b₂ b₃ b₄ x y k ne; intro capture B b₄ capture capture x capture y ne)
    exact b₄ _ _ ne

variable (i : Fin u.cap)

private def OM (c : ℝ) (B : LeafOp D s (some i)) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s
    (some i)))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Raw.Trim ((Nat.cast (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s (some i))) + Nat.cast (upDy
    (Nat.cast (delta% (delta% ρ.1).2) * (s * ParamV.L u ^ 2)))) * c) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s
    (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (LeafOp D s (some i))
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) B)

set_option maxHeartbeats 4000000 in
private lemma om_side {c B} (hb : OM (D := D) (s := s) i c B) :
    SideV W (mount D.script (W.both (some i)) B) ∧
      W.turn l S (some i) (mount D.script (W.both (some i)) B) =
        mount D.script (W.both (some i)) B := by
  have hs : sided B := by
    (suffices q0 : ∀ (capture : ℕ) {B : Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy
                                      (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
                                      (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K}, Raw.Trim ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast
       (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c) B → ∀ (x y : (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s
       (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), B x y ≠ 0 → Raw.Edge x y from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q5 := some i
        let q7 := GermKit.U.standard Type
        let q9 := ParamV.j u q4 s q5
        have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
        let q14 := q9 ^ (u.dim + 1)
        have q34 := ParamV.instNeZeroNatLvl u q5
        have q48 := fun (q1 : ShelfModel.Stage) => have q6 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u q5)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u (ParamV.lvl u q5))) _ (fun i =>
          ParamV.Grid u (ParamV.lvl u q5)) (@Transfer.Prog.models_empty q1) q6 :); have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q5)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy
          (Nat.cast (q2 i) * ParamV.jScale u s q5)) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1) :)
          (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q14) _
          (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q9) _ (fun i => Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s q5))) q17 (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
          (HPadV u.dim q9) _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) q8 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (StationV u q4 s q5) _ (fun i => ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProbeV u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (WheelIdx D s q5) _ (fun i => (ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (WheelIdx D s q5) _ (fun i => (ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q2 i) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q29 :); have q44 := (fun (q31 : Reidx q1)
          (q32 : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy (Nat.cast (q2 (q31.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q31.run i)) * ParamV.jScale u s q5))) × Fin (upDy
          (Nat.cast (q2 (q31.run i)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy (Nat.cast (q2 (q31.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q31.run i)) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 (q31.run i)) * (s * ParamV.L u ^ 2)))) ↥D.K :)) (q33 : Rep q31.stage B q32) => have q35 := (Transfer.Prog.tr_readProp _ ((fun ρ => Raw.Trim ((Nat.cast (upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s q5)) + Nat.cast (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))) * c) ρ.2 : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q32
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q31)) q33) :); have q43 := (fun (q36 : Reidx q31.stage) (q37 : (∀ (i : ShelfModel.Sample), Raw.Trim ((Nat.cast (upDy
          (Nat.cast (q2 (q31.run (q36.run i))) * ParamV.jScale u s q5)) + Nat.cast (upDy (Nat.cast (q2 (q31.run (q36.run i))) * (s * ParamV.L u ^ 2)))) * c) (q32 (q36.run i)) :)) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ D.n _ (fun i => q2 (q31.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q3 q31) q36) :); have q39 := (Transfer.Prog.models_push _ ((fun ρ => Matrix ((ParamV.Grid u
          (ParamV.lvl u q5) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u q5) × Fin
          (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) (LeafOp D s q5) _ B _
          (fun i => q32 (q36.run i)) q38 (@Rep.reidx _ _ _ B q32 q33 q36) :); have q40 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))), ρ.2 x y ≠ 0 → Raw.Edge x y : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix
          ((ParamV.Grid u (ParamV.lvl u q5) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
          (ParamV.lvl u q5) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ q39 :);
          have q42 := (Transfer.finish (sided B) _ q40 (fun (q41 : ShelfModel.Sample) => q0 _ (q37 q41)) :); (Transfer.doneBase q36.stage _ q42 :) :); (Transfer.dischargeProof _ _ _ hb _ q35 q43 :) :); (Transfer.discharge _ _
          (LeafOp D s q5) _ _ q30 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
        exact Transfer.doneClose _ _ q48); clear B hb; intro capture B hb); exact hb.edge
  have hp : Plain D.n (W.both (some i)) (mount D.script (W.both (some i)) B) := by
    refine mount_plain ?_ ?_ (W.coarse (some i) c)
    · (suffices q0 : ∀ (capture : ℕ), ∀ {x14 : Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin
                                           (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
                                           (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K}, (@Raw.Trim u D.K (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s
         (some i))) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) (OM._proof_1 i) ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c) x14) → Tag x14
         ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := some i
          let q6 := ParamV.lvl u q5
          let q7 := GermKit.U.standard Type
          let q9 := ParamV.j u q4 s q5
          have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
          let q14 := q9 ^ (u.dim + 1)
          let q17 := HFin q14
          let q19 := HFin q9
          let q22 := HPadV u.dim q9
          let q25 := StationV u q4 s q5
          let q28 := ParamV.k u q4 s
          let q31 := ProbeV u q4 s
          have q40 := ParamV.instNeZeroNatLvl u q5
          let q61 := ProdObj q25 q31
          let q64 : (Hy ℝ) := hnatCast q9
          let q65 : (Hy ℝ) := hnatCast q28
          let q66 := q64 + q65
          let q75 := q66 * std c
          have q85 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u q6)) _ (fun i => ParamV.Grid u q6) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
            (ParamV.Grid u q6)) :); have q83 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q5)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))
            (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
            (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q17 _ (fun i => Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) q18
            (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q22 _ (fun i => Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q25 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :)
            (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy
            (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q31 _
            (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q26 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
            (WheelIdx D s q5) _ (fun i => (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :)
            (@Transfer.Prog.models_empty q1) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (WheelIdx D s q5) _ (fun i => (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin
            (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q35 :); have q81 := (fun
            (q37 : Reidx q1) (q38 : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s q5))) × Fin
            (upDy (Nat.cast (q2 (q37.run i)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run i)) * ParamV.jScale u s q5))) × Fin
            (upDy (Nat.cast (q2 (q37.run i)) * (s * ParamV.L u ^ 2)))) ↥D.K :)) (q39 : Rep q37.stage B q38) => have q41 := (Transfer.Prog.tr_readProp _ ((fun ρ => Raw.Trim ((Nat.cast (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5)) + Nat.cast
            (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))) * c) ρ.2 : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q38 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q37)) q39) :); have q80 := (fun (q42 : Reidx q37.stage) (q43 : (∀ (i : ShelfModel.Sample), Raw.Trim ((Nat.cast (upDy (Nat.cast (q2 (q37.run
            (q42.run i))) * ParamV.jScale u s q5)) + Nat.cast (upDy (Nat.cast (q2 (q37.run (q42.run i))) * (s * ParamV.L u ^ 2)))) * c) (q38 (q42.run i)) :)) => have q44 := (@Transfer.tr_std q42.stage Type (ParamV.Grid u q6) :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u q6)) _ (fun i => ParamV.Grid u q6) (@Transfer.Prog.models_empty q42.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q4 _ (fun i => q2 (q37.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q37) q42) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
            (ParamV.jScale u s q5)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5))
            (@Transfer.Prog.models_empty q42.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1) :)
            (@Transfer.Prog.models_empty q42.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q48) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q7 _ q17 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q42.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q7 _ q19 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5))) q51 (@Transfer.Prog.rep_readType _ _ _ _ _ q48) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :);
            have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q22 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run
            (q42.run i))) * ParamV.jScale u s q5)) :) q45 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q25 _ (fun i =>
            ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5)) :)
            (@Transfer.Prog.models_empty q42.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 (q37.run (q42.run i))) * (s * ParamV.L u ^ 2)) :)
            (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q46) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :);
            have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * (s * ParamV.L u ^ 2))) :) q56 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 × ρ.2) _ _ q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q61 _ (fun i => (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 (q37.run (q42.run i))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q42.stage) q60 :); have q63 := (Transfer.Prog.models_push _
            (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) (HMatrix q61 q61 ↥D.K) _ B _ (fun i => q38 (q42.run i)) q62 (@Rep.reidx _ _ _ B q38 q39 q42) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q48 :);
            have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q64 _ (fun i => Nat.cast (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5))) (@Transfer.Prog.models_empty q42.stage) q67 :);
            have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q28) _ q57 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q65 _ ((fun i => Nat.cast (upDy (Nat.cast (q2 (q37.run
            (q42.run i))) * (s * ParamV.L u ^ 2))) : (ShelfModel.Sample → ℝ)) :) q68 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q64 q65) _ q70 :); have q72 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) (fixed ℝ) _ q66 _ ((fun i => Nat.cast (upDy (Nat.cast (q2 (q37.run (q42.run i))) * ParamV.jScale u s q5)) + Nat.cast (upDy (Nat.cast (q2 (q37.run (q42.run i))) * (s * ParamV.L u ^ 2))) : (ShelfModel.Sample → ℝ)) :)
            (@Transfer.Prog.models_empty q42.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q72 (@Transfer.tr_std q42.stage ℝ c) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMulHy._proof_1 ℝ Real.instMul q66 (std c)) _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q75 _ (fun i => (Nat.cast (upDy (Nat.cast (q2 (q37.run
            (q42.run i))) * ParamV.jScale u s q5)) + Nat.cast (upDy (Nat.cast (q2 (q37.run (q42.run i))) * (s * ParamV.L u ^ 2)))) * c :) q63 q74 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q76 :);
            have q79 := (Transfer.finish (HTag B q75) _ q77 (fun (q78 : ShelfModel.Sample) => q0 _ (q43 q78)) :); (Transfer.doneBase q42.stage _ q79 :) :); (Transfer.dischargeProof _ _ _ hb _ q41 q80 :) :); (Transfer.discharge _ _
            (LeafOp D s q5) _ _ q36 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :)
          exact Transfer.doneClose _ _ q85); clear B hb hs; intro capture B hb); exact hb.tag
    · (suffices q0 : ∀ (capture : ℕ) {B : Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy
                                        (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
                                        (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K}, Raw.Trim ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast
         (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c) B → IsUnit B from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := some i
          let q6 := ParamV.lvl u q5
          let q7 := GermKit.U.standard Type
          let q8 := fixed (ParamV.Grid u q6)
          let q10 := ParamV.j u q4 s q5
          have q11 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q10
          let q15 := q10 ^ (u.dim + 1)
          let q18 := HFin q15
          let q20 := HFin q10
          let q23 := HPadV u.dim q10
          let q26 := StationV u q4 s q5
          let q29 := ParamV.k u q4 s
          let q32 := ProbeV u q4 s
          have q41 := ParamV.instNeZeroNatLvl u q5
          let q62 := ProdObj q26 q32
          have q64 := @instHIdxProdObj._proof_1 q26 q32 instHIdxProdObj (instHIdxHFin q29)
          have q65 := @instHIdxProdObj._proof_1 q8 q23 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q6)) instHIdxProdObj
          have q66 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q6) GridV.instFintype
          have q69 := @instHIdxProdObj._proof_1 q18 q20 (instHIdxHFin q15) (instHIdxHFin q10)
          have q79 := @instHIdxProdObj._proof_2 q26 q32 instHIdxProdObj (instHIdxHFin q29)
          have q80 := @instHIdxProdObj._proof_2 q8 q23 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q6)) instHIdxProdObj
          have q81 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (ParamV.Grid u q6) (fun a b => Subtype.instDecidableEq a b)
          have q84 := @instHIdxProdObj._proof_2 q18 q20 (instHIdxHFin q15) (instHIdxHFin q10)
          have q103 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => ParamV.Grid u q6) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u q6)) :);
            have q101 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q5)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))
            (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
            (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q20 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) q19
            (@Transfer.Prog.rep_readType q1 _ _ _ _ q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast
            (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) q9 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :);
            have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :)
            (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q12 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => upDy
            (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q32 _
            (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q27 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
            (WheelIdx D s q5) _ (fun i => (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :)
            (@Transfer.Prog.models_empty q1) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (WheelIdx D s q5) _ (fun i => (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin
            (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q36 :); have q99 := (fun
            (q38 : Reidx q1) (q39 : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s q5))) × Fin
            (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run i)) * ParamV.jScale u s q5))) × Fin
            (upDy (Nat.cast (q2 (q38.run i)) * (s * ParamV.L u ^ 2)))) ↥D.K :)) (q40 : Rep q38.stage B q39) => have q42 := (Transfer.Prog.tr_readProp _ ((fun ρ => Raw.Trim ((Nat.cast (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5)) + Nat.cast
            (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))) * c) ρ.2 : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q39 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q38)) q40) :); have q98 := (fun (q43 : Reidx q38.stage) (q44 : (∀ (i : ShelfModel.Sample), Raw.Trim ((Nat.cast (upDy (Nat.cast (q2 (q38.run
            (q43.run i))) * ParamV.jScale u s q5)) + Nat.cast (upDy (Nat.cast (q2 (q38.run (q43.run i))) * (s * ParamV.L u ^ 2)))) * c) (q39 (q43.run i)) :)) => have q45 := (@Transfer.tr_std q43.stage Type (ParamV.Grid u q6) :);
            have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => ParamV.Grid u q6) (@Transfer.Prog.models_empty q43.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
            (q38.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q3 q38) q43) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q5)) _ q47 :);
            have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5)) (@Transfer.Prog.models_empty q43.stage) q48 :);
            have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q43.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q49) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Fin (upDy (Nat.cast (q2
            (q38.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q43.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q20 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run
            (q43.run i))) * ParamV.jScale u s q5))) q52 (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5)) :) q46 q54 :);
            have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q38.run
            (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5)) :) (@Transfer.Prog.models_empty q43.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
            ℕ) (fixed ℕ) _ q29 _ (fun i => upDy (Nat.cast (q2 (q38.run (q43.run i))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4
            (s * ParamV.L u ^ 2 :)) _ q47) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q32 _ (fun i => Fin (upDy (Nat.cast (q2 (q38.run
            (q43.run i))) * (s * ParamV.L u ^ 2))) :) q57 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q62 _ (fun i =>
            (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q38.run (q43.run i))) * ParamV.jScale u s q5))) × Fin (upDy (Nat.cast (q2 (q38.run
            (q43.run i))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q43.stage) q61 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ q66 _ (@Transfer.Prog.models_empty q43.stage) :); have q68 := (Transfer.Prog.models_push _
            (fun ρ => Fintype ρ.1.2) (FintObj q8) _ idxFin _ (fun i => inferInstance) q55 q67 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q15) _ q50 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
            Fintype ρ.1.2) (FintObj q18) _ idxFin _ (fun i => inferInstance) q53 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q10) _ q49 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
            (FintObj q20) _ idxFin _ (fun i => inferInstance) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q23) _ idxFin _ (fun i => inferInstance) q68
            (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q73) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q26) _ idxFin _ (fun i => inferInstance) q60 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q74) :);
            have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q29) _ q58 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q32) _ idxFin _ (fun i => inferInstance) q75 q76 :);
            have q78 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q62) _ idxFin _ (fun i => inferInstance) q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q77) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ q81 _
            (@Transfer.Prog.models_empty q43.stage) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q8) _ idxDec _ (fun i => inferInstance) q55 q82 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
            (instHIdxHFin._proof_2 q15) _ q50 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q18) _ idxDec _ (fun i => inferInstance) q53 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
            (instHIdxHFin._proof_2 q10) _ q49 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q20) _ idxDec _ (fun i => inferInstance) q86 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
            DecidableEq ρ.1.2) (DecEqObj q23) _ idxDec _ (fun i => inferInstance) q83 (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q88) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q26) _ idxDec _ (fun i =>
            inferInstance) q60 (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q89) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q29) _ q58 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2)
            (DecEqObj q32) _ idxDec _ (fun i => inferInstance) q90 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q62) _ idxDec _ (fun i => inferInstance) q78
            (Transfer.Prog.rep_read _ _ _ _ _ q79 _ q92) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) (HMatrix q62 q62 ↥D.K) _ B _ (fun i => q39 (q43.run i)) q93 (@Rep.reidx _ _ _ B q39 q40 q43) :);
            have q95 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) => @IsUnit (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Semiring.toMonoid
            (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Matrix.semiring ρ.1.1.1.2 ↥D.K _ ρ.1.1.2 ρ.1.2)) ρ.2) _ _ q94 :); have q97 := (Transfer.finish _ _ q95 (fun (q96 : ShelfModel.Sample) => q0 _ (q44 q96)) :);
            (Transfer.doneBase q43.stage _ q97 :) :); (Transfer.dischargeProof _ _ _ hb _ q42 q98 :) :); (Transfer.discharge _ _ (LeafOp D s q5) _ _ q37 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q101 :)
          exact Transfer.doneClose _ _ q103); clear B hb hs; intro capture B hb); exact hb.unit
  exact ⟨⟨⟨W.both_on ..,hp.pure,hp.rat,hp.unit⟩, W.sided_tri (some i) hs,
    fun _ _ _ h => Op.diag_inflate (W.orth_fl_both i) h⟩, W.sided_turn l S (some i) hs⟩

private def OMat (e : Fin u.dim) : LeafOp D s (some i) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u (some i)) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (CoordV u (ParamV.lvl u
    (some i)) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => J.formal (ParamV.lvl u (some i)) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s
    (some i))) (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2))) e) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (LeafOp D s (some i)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q6 := some i
       let q8 := GermKit.U.standard Type
       let q10 := ParamV.j u q4 s q6
       have q11 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q10
       let q15 := q10 ^ (u.dim + 1)
       have q32 := @ActDataV.nf u D
       have q33 := @ActDataV.gal u D
       have q37 := fun (q1 : ShelfModel.Stage) => have q7 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u q6)) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed (ParamV.Grid u (ParamV.lvl u q6))) _ (fun i =>
         ParamV.Grid u (ParamV.lvl u q6)) (@Transfer.Prog.models_empty q1) q7 :); have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
         (ParamV.jScale u s q6)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q6)) (@Transfer.Prog.models_empty q1) q13 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q6) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin q15) _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6) ^ (u.dim + 1)) :)
         (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin q10) _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6))) q18 (@Transfer.Prog.rep_readType q1 _ _ _ _ q14) :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HPadV u.dim q10) _ (fun i => Fin (upDy (Nat.cast
         (q2 i) * ParamV.jScale u s q6) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6)) :) q9 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _
         (fun ρ => Type) q8 _ (StationV u q4 s q6) _ (fun i => ParamV.Grid u (ParamV.lvl u q6) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6)) :)
         (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q12 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _
         (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q8 _ (ProbeV u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q23 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _
         (fun ρ => Type) q8 _ (WheelIdx D s q6) _ (fun i => (ParamV.Grid u (ParamV.lvl u q6) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6))) × Fin (upDy (Nat.cast
         (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (WheelIdx D s q6) _ (fun i => (ParamV.Grid u (ParamV.lvl u q6) × Fin (upDy (Nat.cast
         (q2 i) * ParamV.jScale u s q6) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q6))) × Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q29 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q30 :); have q34 := (Transfer.Prog.fits _ ((fun ρ => Matrix (CoordV u (ParamV.lvl u q6) (upDy (Nat.cast ρ.2 * ParamV.jScale u s q6)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (CoordV u
         (ParamV.lvl u q6) (upDy (Nat.cast ρ.2 * ParamV.jScale u s q6)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => J.formal (ParamV.lvl u q6) (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s q6)) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) e : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (CoordV u (ParamV.lvl u q6) (upDy (Nat.cast ρ.2 * ParamV.jScale u s q6)) × Fin (upDy
         (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (CoordV u (ParamV.lvl u q6) (upDy (Nat.cast ρ.2 * ParamV.jScale u s q6)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (LeafOp D s q6) _ q5 q31 :);
         (Transfer.doneBase q1 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
       exact Transfer.doneClose _ _ q37))

set_option maxHeartbeats 4000000 in
lemma step_ord (hp : (F.table (some i)).Site P)
    {a b : F.Path (some i)} {e : Fin u.dim} {c : ℝ}
    (h : ∀ᶠ j in atTop, (F.table (some i)).Link J P a b e c j) :
    StepV W J l S (W.term F l S (some i) P a) (W.term F l S (some i) P b) := by
  obtain ⟨L,R,hL,hR,h⟩ :
      ∃ L R : LeafOp D s (some i), OM i c L ∧ OM i c R ∧
        short (tinyV u) (rawMat F (some i) P b -
          L * OMat J i e * R * rawMat F (some i) P a) := by
    have hj := W.late (some i) h
    (suffices q0 : ∀ (capture : ℕ), Raw.Table.Link (F.table (some i)) J P a b e c (upDy (Nat.cast capture * ParamV.jScale u s (some i))) → ∃ L R, Raw.Trim ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c) L ∧ Raw.Trim ((Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s (some i))) + Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) * c) R ∧ Nat.cast (Matrix.rank
       (Raw.Table.forward (F.table (some i)) P b (upDy (Nat.cast capture * ParamV.jScale u s (some i))) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) - L * J.formal (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s
       (some i))) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) e * R * Raw.Table.forward (F.table (some i)) P a (upDy (Nat.cast capture * ParamV.jScale u s (some i))) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))))) ≤ tinyV u * Nat.cast (Fintype.card ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        let q7 := some i
        let q8 := ParamV.lvl u q7
        have q9 := ParamV.instNeZeroNatLvl u q7
        have q10 := @ActDataV.nf u D
        have q11 := @ActDataV.gal u D
        let q13 := GermKit.U.standard Type
        let q14 := fixed (ParamV.Grid u q8)
        let q16 := ParamV.j u q4 s q7
        have q17 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q16
        let q21 := q16 ^ (u.dim + 1)
        let q24 := HFin q21
        let q26 := HFin q16
        let q29 := HPadV u.dim q16
        let q32 := StationV u q4 s q7
        let q35 := ParamV.k u q4 s
        let q38 := ProbeV u q4 s
        let q41 := WheelIdx D s q7
        let q46 := LeafOp D s q7
        have q93 := @instHIdxProdObj._proof_1 q32 q38 instHIdxProdObj (instHIdxHFin q35)
        have q94 := @instHIdxProdObj._proof_1 q14 q29 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q8)) instHIdxProdObj
        have q95 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q8) GridV.instFintype
        have q98 := @instHIdxProdObj._proof_1 q24 q26 (instHIdxHFin q21) (instHIdxHFin q16)
        have q108 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q109 := @SubringClass.addSubgroupClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q108)
        let q110 := HMatrix q41 q41 ↥D.K
        let q111 : (Obj.El q110) := rawMat F q7 P b
        let q114 : (Obj.El q110) := rawMat F q7 P a
        have q151 := fun (q123 : ShelfModel.Stage) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q14 _ (fun i => ParamV.Grid u q8) (@Transfer.Prog.models_empty q123) (@Transfer.tr_std q123 Type (ParamV.Grid u q8)) :);
          have q149 := (fun (q124 : ShelfModel.Sample → ℕ) (q125 : Rep q123 q4 q124) => have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q124 (@Transfer.Prog.models_empty q123) q125 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ q17 _ (@Transfer.Prog.models_push q123 (PUnit.{1}) _ _ _ q16 _ _ (@Transfer.Prog.models_empty q123) (@Transfer.Prog.rep_read q123 _ _ _ _ _ (dyLen._proof_1 q4
          (ParamV.jScale u s q7)) _ (@Transfer.Prog.models_push q123 (PUnit.{1}) _ _ _ q4 _ q124 (@Transfer.Prog.models_empty q123) q125))) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => upDy
          (Nat.cast (q124 i) * ParamV.jScale u s q7) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q123) q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q24 _ (fun i => Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q123) q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q124
          (@Transfer.Prog.models_empty q123) q125 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q7)) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i =>
          upDy (Nat.cast (q124 i) * ParamV.jScale u s q7)) (@Transfer.Prog.models_empty q123) q133 :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q26 _ (fun i => Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7))) q131 q135 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q29 _ (fun i => Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7)) :) q127 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q32 _ (fun i => ParamV.Grid u q8 × Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q124 i) * ParamV.jScale u s q7)) :) (@Transfer.Prog.models_empty q123) q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => upDy (Nat.cast (q124 i) * (s * ParamV.L u ^ 2)) :)
          (@Transfer.Prog.models_empty q123) (@Transfer.Prog.rep_read q123 _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q132) :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q141 :);
          have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q38 _ (fun i => Fin (upDy (Nat.cast (q124 i) * (s * ParamV.L u ^ 2))) :) q140 q142 :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q143 :);
          have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7))) × Fin
          (upDy (Nat.cast (q124 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q123) q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast
          (q124 i) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q124 i) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q124 i) * (s * ParamV.L u ^ 2))) :) q145 q144 :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q146 :); have q148 := (Transfer.Prog.fits _ ((fun ρ => Matrix (CoordV u q8 (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (CoordV u q8 (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q7)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => J.formal q8 (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7)) (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) e : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (CoordV u q8 (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (CoordV u q8 (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q7)) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ q46 _ q126 q147 :); (Transfer.doneBase q123 _ q148 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123 Type ℕ) q149 :)
        have q167 := ParamV.instNeZeroNatLvl u q7
        have q168 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q108)
        have q179 := fun (q1 : ShelfModel.Stage) => have q177 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q175 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Raw.Table.Link (F.table q7) J P a b e c (upDy
          (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7))) => have q12 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u q8) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q14 _ (fun i => ParamV.Grid u q8)
          (@Transfer.Prog.models_empty q5.stage) q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q7)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s q7)) (@Transfer.Prog.models_empty q5.stage) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q24 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q23 :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7))) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :);
          have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7)) :) q15 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q32 _ (fun i => ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s q7)) :) (@Transfer.Prog.models_empty q5.stage) q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q18 :); have q36 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q5.stage) q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q38 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) :) q33 q37 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q5.stage) q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i =>
          (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2
          (q5.run i)) * (s * ParamV.L u ^ 2))) :) q42 q40 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q43 :);
          have q171 : (∀ (q45 : Obj.El q46) (q47 : Reidx q5.stage) (q48 : (i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
            (q5.run (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * (s * ParamV.L u ^ 2)))) ↥D.K), Rep q47.stage q45 q48 → Transfer.Tr q47.stage (∃ x, OM i c q45 ∧ OM i c x ∧ short (tinyV u) (q111 - q45 * OMat J i e * x * q114)) fun i => ∃ y, Raw.Trim ((Nat.cast (upDy (Nat.cast
            (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2)))) * c) (q48 i) ∧ Raw.Trim ((Nat.cast (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * ParamV.jScale u s q7)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2)))) * c) y ∧ Nat.cast (Matrix.rank (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))) - q48 i * J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * (s * ParamV.L u ^ 2))) e * y * Raw.Table.forward (F.table q7) P a (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * (s * ParamV.L u ^ 2))))) ≤ tinyV u * Nat.cast (Fintype.card ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
            (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))))) :) := (fun (q45 : Obj.El q46) (q47 : Reidx q5.stage) (q48 : ((i : ShelfModel.Sample) → Matrix
          ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7))) × Fin
          (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2)))) ↥D.K :)) (q49 : Rep q47.stage q45 q48) => have q50 := (@Transfer.tr_std q47.stage Type (ParamV.Grid u q8) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q14 _ (fun i => ParamV.Grid u q8) (@Transfer.Prog.models_empty q47.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * ParamV.jScale u s q7)) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q7)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q47))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q47.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q52) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q24 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q47.stage) q54 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7))) q55 (@Transfer.Prog.rep_readType _ _ _ _ _ q52) :);
          have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) :) q51 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q32 _ (fun i => ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * ParamV.jScale u s q7)) :) (@Transfer.Prog.models_empty q47.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q47))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q38 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))) :) q60 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q47.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast
          (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))) :) q65 q64 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q66 :); let q112 := (q45 * OMat J i e :);
          have q122 := (@HMatrix.mul._proof_1 q41 q41 q41 ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q45 (OMat J i e) :);
          have q169 : (∀ (q68 : Obj.El q46) (q69 : Reidx q47.stage) (q70 : (i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat
            (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin
            (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2
            (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K), Rep q69.stage (α := fun (i : ShelfModel.Sample) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2
            (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) q68 q70 → Transfer.Tr q69.stage
            (OM i c q45 ∧ OM i c q68 ∧ short (tinyV u) (q111 - q112 * q68 * q114)) fun (i_1 : ShelfModel.Sample) => Raw.Trim (u := u) (K := D.K) (d := q8) (j := upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd
            (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run
            (q47.run (q69.run i_1))))) (q48 (q69.run i_1))))) * ParamV.jScale u s q7)) (k := upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy
            (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd
            (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin
            (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1))))) (q48 (q69.run i_1))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))
            (HAdd.hAdd (α := ℝ) (Nat.cast (upDy (Nat.cast (Sigma.snd (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd
            (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
            Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1))))) (q48 (q69.run i_1))))) * ParamV.jScale u s q7))) (Nat.cast (upDy (Nat.cast (Sigma.snd
            (β := fun (x : PUnit.{1}) => ℕ) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat
            (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
            ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) =>
            ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin
            (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast
            (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat
            (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk
            (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1))))) (q48 (q69.run i_1))))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) * c) (Sigma.snd (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin
            (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast
            (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat
            (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk
            (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (ρ.snd (β := fun (x : PUnit.{1}) => ℕ)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (ρ.snd (β := fun
            (x : PUnit.{1}) => ℕ)) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1))))) (q48 (q69.run i_1)))) ∧ Raw.Trim (u := u) (K := D.K) (d := q8)
            (j := upDy (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s
            (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2
            (q5.run (q47.run (q69.run i_1))))) (q70 i_1)).1.2 * ParamV.jScale u s q7)) (k := upDy (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u
            (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy
            (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1))))) (q70 i_1)).1.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) (HAdd.hAdd (α := ℝ)
            (Nat.cast (upDy (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s
            (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2
            (q5.run (q47.run (q69.run i_1))))) (q70 i_1)).1.2 * ParamV.jScale u s q7))) (Nat.cast (upDy (Nat.cast (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u
            (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy
            (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1))))) (q70 i_1)).1.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) * c) (Sigma.mk
            (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s
            (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin
            (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q2 (q5.run (q47.run (q69.run i_1)))))
            (q70 i_1)).2 ∧ Nat.cast (Matrix.rank (m := Sigma.snd (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun
            (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => Matrix (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
            (x : PUnit.{1}) => Type)) (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.mk (β := fun
            (ρ : (ρ : (_ : Unit) × Type) × Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) => Matrix (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (ρ.fst
            (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk
            (β := fun (ρ : Unit) => Type) () ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) inferInstance) (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2
            (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) - HMul.hMul (α := Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast
            (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast
            (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (q48 (q69.run i_1)) (J.formal q8 (upDy (Nat.cast
            (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) e) * q70 i_1 * Raw.Table.forward (F.table q7) P a (upDy
            (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))))))) (n := Sigma.snd (β := fun (x : PUnit.{1}) =>
            Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) =>
            Matrix (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun
            (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) => Matrix (ρ.fst (β := fun (ρ : (_ : Unit) × Type) =>
            Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) ↥D.K) (Sigma.mk
            (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) inferInstance) (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run
            (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) - HMul.hMul (α := Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat
            (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
            ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (q48 (q69.run i_1)) (J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) e) * q70 i_1 * Raw.Table.forward (F.table q7) P a (upDy (Nat.cast (q2 (q5.run
            (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))))))) (R := ↥D.K) (Sigma.snd (β := fun
            (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) => Matrix (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun
            (x : PUnit.{1}) => Type)) (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.mk (β := fun
            (ρ : (ρ : (_ : Unit) × Type) × Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) => Matrix (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (ρ.fst
            (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk
            (β := fun (ρ : Unit) => Type) () ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) inferInstance) (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2
            (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) - HMul.hMul (α := Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast
            (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast
            (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (q48 (q69.run i_1)) (J.formal q8 (upDy (Nat.cast
            (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) e) * q70 i_1 * Raw.Table.forward (F.table q7) P a (upDy
            (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))))) ≤ tinyV u * Nat.cast (Fintype.card (Sigma.snd
            (β := fun (x : PUnit.{1}) => Type) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (ρ.snd (β := fun
            (x : PUnit.{1}) => Type))) => Matrix (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) => Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Type) =>
            Fintype (ρ.snd (β := fun (x : PUnit.{1}) => Type))).snd (β := fun (x : PUnit.{1}) => Type)) ↥D.K) (Sigma.mk (β := fun (ρ : (ρ : (_ : Unit) × Type) × Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) => Matrix (ρ.fst (β := fun
            (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) => Type)) (ρ.fst (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))).snd (β := fun (ρ : Unit) =>
            Type)) ↥D.K) (Sigma.mk (β := fun (ρ : (_ : Unit) × Type) => Fintype (ρ.snd (β := fun (ρ : Unit) => Type))) (Sigma.mk (β := fun (ρ : Unit) => Type) () ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))) inferInstance) (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run
            (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) - HMul.hMul (α := Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat
            (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))
            ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * ParamV.jScale u s q7) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K) (q48 (q69.run i_1)) (J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run
            (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) e) * q70 i_1 * Raw.Table.forward (F.table q7) P a (upDy (Nat.cast (q2 (q5.run
            (q47.run (q69.run i_1)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i_1)))) * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))))))))) :) := (fun (q68 : Obj.El q46) (q69 : Reidx q47.stage)
          (q70 : ((i : ShelfModel.Sample) → Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))) ↥D.K :))
          (q71 : Rep q69.stage q68 q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run (q47.run (q69.run i)))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q47) q69) :); have q73 := (Transfer.Prog.models_push _ ((fun ρ => Matrix ((ParamV.Grid u q8 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q8 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) q46 _ q45 _ (fun i => q48 (q69.run i)) q72 (@Rep.reidx _ q46 _ q45 q48 q49 q69) :);
          have q74 := (Transfer.Prog.tr_readProp _ ((fun ρ => Raw.Trim ((Nat.cast (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q7)) + Nat.cast (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))) * c) ρ.2 : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix
          ((ParamV.Grid u q8 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u q8 × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ q73 :);
          have q75 := (@Transfer.tr_std q69.stage Type (ParamV.Grid u q8) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q14 _ (fun i => ParamV.Grid u q8) (@Transfer.Prog.models_empty q69.stage) q75 :);
          have q77 := (Transfer.Prog.rep_read _ _ _ _ _ q17 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q16 _ _ (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q7)) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q47) q69)))) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _
          (fun i => upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q69.stage) q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q78 :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q24 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q69.stage) q79 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (@Transfer.Prog.models_empty q69.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q7)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q47) q69))) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q26 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) q80 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q29 _ (fun i => Fin (upDy (Nat.cast
          (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) :) q76 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q32 _ (fun i => ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) :) (@Transfer.Prog.models_empty q69.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q47) q69))) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ q38 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q87 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q90 :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q69.stage) q91 :);
          have q96 := (Transfer.Prog.rep_read _ _ _ _ _ q95 _ (@Transfer.Prog.models_empty q69.stage) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q14) _ idxFin _ (fun i => inferInstance) q85 q96 :);
          have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q21) _ q78 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q24) _ idxFin _ (fun i => inferInstance) q83 q99 :);
          have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q16) _ q81 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q26) _ idxFin _ (fun i => inferInstance) q100 q101 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q29) _ idxFin _ (fun i => inferInstance) q97 (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q102) :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
          Fintype ρ.1.2) (FintObj q32) _ idxFin _ (fun i => inferInstance) q90 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q103) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q35) _ q88 :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q38) _ idxFin _ (fun i => inferInstance) q104 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj q41) _ idxFin _ (fun i =>
          inferInstance) q92 (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q106) :); let q113 := (q112 * q68 :); let q115 := (q113 * q114 :); have q116 := (@HMatrix.instSubEl._proof_1 q41 q41 ↥D.K AddSubgroupClass.sub q111 q115 :);
          have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F q7 P b) _ q72 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q92 q91 :); have q119 := (@Transfer.Prog.models_push q69.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) q110 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q41) q41) q111 ((fun i => ⟨⟨PUnit.unit, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => Raw.Table.forward
          (F.table q7) P b (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q118 q117 :);
          have q120 := (@HMatrix.mul._proof_1 q41 q41 q41 ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q113 q114 :);
          have q121 := (@HMatrix.mul._proof_1 q41 q41 q41 ↥D.K Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q112 q68 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q151) _ q72 :);
          have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q118 q91 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj q41) _ idxFin _ (fun i => inferInstance) q153 (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q106) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 _ q45 _ (fun i => q48
          (q69.run i)) q154 (Rep.reidx q49 q69) :); have q156 := (@Transfer.Prog.models_push q69.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q41) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q41) q41) q41) idxFin) q45) (OMat J i e) ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, q48 (q69.run i)⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K)) :) (fun i =>
          J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) e :) q155 q152 :);
          have q157 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q41) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q41) q41) q41) idxFin) q112 ((fun i => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)) :) (fun i => q48 (q69.run i) * J.formal q8 (upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) e :) q154 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q156) :); have q158 := (Transfer.Prog.models_push _
          (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 _ q68 _ q70 q157 q71 :); have q159 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q41) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q41) q41) q41) idxFin) q113 ((fun i => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q8 × Fin (upDy (Nat.cast
          (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)) :) (fun i => q48 (q69.run i) * J.formal q8 (upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) e * q70 i :) q154 (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q158) :);
          have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F q7 P a) _ q72 :); have q161 := (@Transfer.Prog.models_push q69.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K) q110 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q41)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q13 Transfer.Prog.empty q41) q41) q41) idxFin) q113) q114 ((fun i => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, q48 (q69.run i) * J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * (s * ParamV.L u ^ 2))) e * q70 i⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 ↥D.K)) :) (fun i => Raw.Table.forward
          (F.table q7) P a (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q159 q160 :);
          have q162 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ↥D.K) q110 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          Matrix ρ.1.2 ρ.2 ↥D.K) q110 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q41) q41) q111) q115 ((fun i =>
          ⟨⟨⟨PUnit.unit, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy
          (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩, Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ↥D.K)) :) (fun i => q48
          (q69.run i) * J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) e * q70 i * Raw.Table.forward (F.table q7) P a
          (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q119 (Transfer.Prog.rep_read _ _ _ _ _ q120 _ q161) :);
          let q163 := (q111 - q115 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q110 _ q163 _ (fun i => Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run (q47.run
          (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) - q48 (q69.run i) * J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7))
          (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) e * q70 i * Raw.Table.forward (F.table q7) P a (upDy (Nat.cast (q2 (q5.run (q47.run (q69.run i)))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run
          (q47.run (q69.run i)))) * (s * ParamV.L u ^ 2))) :) q107 (Transfer.Prog.rep_read _ _ _ _ _ q116 _ q162) :); have q165 := (Transfer.Prog.tr_readProp _ (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) => @LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank ρ.1.1.2 ρ.1.1.2 ↥D.K ρ.1.2 _ ρ.2)) (@HMul.hMul ℝ ℝ ℝ _ (tinyV u) (@Nat.cast ℝ _
          (@Fintype.card ρ.1.1.2 ρ.1.2)))) _ _ q164 :); have q166 := (Transfer.tr_and (OM i c q68) (short (tinyV u) q163) _ _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q46 _ q68 _ q70 q72 q71)) q165 :);
          (Transfer.tr_and (OM i c q45) _ _ _ q74 q166 :) :); (Transfer.tr_ex q46 _ (fun R => OM i c q45 ∧ OM i c R ∧ short (tinyV u) (q111 - q112 * R * q114)) (fun i R => Raw.Trim ((Nat.cast (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * ParamV.jScale u s q7)) + Nat.cast (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2)))) * c) (q48 i) ∧ Raw.Trim ((Nat.cast (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) + Nat.cast
          (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2)))) * c) R ∧ Nat.cast (Matrix.rank (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * (s * ParamV.L u ^ 2))) - q48 i * J.formal q8 (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))) e * R * Raw.Table.forward
          (F.table q7) P a (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run (q47.run i))) * (s * ParamV.L u ^ 2))))) ≤ tinyV u * Nat.cast (Fintype.card ((ParamV.Grid u q8 × Fin (upDy (Nat.cast
          (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q47.run i))) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run
          (q47.run i))) * (s * ParamV.L u ^ 2))))) :) q67 q169 :) :); have q172 := (Transfer.tr_ex q46 _ (fun L => ∃ R, OM i c L ∧ OM i c R ∧ short (tinyV u) (q111 - L * OMat J i e * R * q114)) (fun i L => ∃ R, Raw.Trim ((Nat.cast (upDy
          (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7)) + Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2)))) * c) L ∧ Raw.Trim ((Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7)) + Nat.cast (upDy
          (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2)))) * c) R ∧ Nat.cast (Matrix.rank (Raw.Table.forward (F.table q7) P b (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2
          (q5.run i)) * (s * ParamV.L u ^ 2))) - L * J.formal q8 (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) e * R * Raw.Table.forward (F.table q7) P a (upDy (Nat.cast
          (q2 (q5.run i)) * ParamV.jScale u s q7)) (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))))) ≤ tinyV u * Nat.cast (Fintype.card ((ParamV.Grid u q8 × Fin (upDy (Nat.cast (q2
          (q5.run i)) * ParamV.jScale u s q7) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i)) * ParamV.jScale u s q7))) × Fin (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))))) :) q44 q171 :);
          have q174 := (Transfer.finish _ _ q172 (fun (q173 : ShelfModel.Sample) => q0 _ (q6 q173)) :); (Transfer.doneBase q5.stage _ q174 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q177 :)
        exact Transfer.doneClose _ _ q179); clear hj; intro capture hj)
    exact hj _
  obtain ⟨sl,tl⟩ := om_side W l S i hL
  obtain ⟨sr,tr⟩ := om_side W l S i hR
  left
  refine ⟨i,e,_,_,sl,sr,?_⟩
  rw [← tl, ← tr, ← W.turn_testO _ l S i e, ← turn_raw, ← turn_raw, ← map_mul,
    ← map_mul, ← map_mul, ← map_sub]
  have rf := (W.frameO_valid J i e).good.rat
  have r := (W.raw_rat F (some i) hp b).sub
    (((sl.rat.mul rf).mul sr.rat).mul (W.raw_rat F (some i) hp a))
  rw [show (W.frameO J i e).raw =
    mount D.script (W.both (some i)) (OMat J i e) by
      rw [mount_apply]; change Op.inflate _ (ArchKitV.formalOp ..) = _
      refine congrArg (Op.inflate _) ?_
      (suffices q0 : ∀ (capture : ℕ), @Eq (Matrix ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy
         (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin
         (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) (MonoidAlgebra (↥D.K) Gate)) (@Matrix.map ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
         (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin
         (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K (MonoidAlgebra (↥D.K) Gate) (J.formal (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s
         (some i))) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) e) (@MonoidAlgebra.single ↥D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (@Matrix.map
         ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin (upDy
         (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) × Fin
         (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ActDataV.script D).K) (@MonoidAlgebra ((ActDataV.script D).K) Gate (@DivisionSemiring.toSemiring ((ActDataV.script D).K) (@Semifield.toDivisionSemiring ((ActDataV.script D).K)
         (@Field.toSemifield ((ActDataV.script D).K) ((ActDataV.script D).field))))) (J.formal (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s (some i))) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) e)
         (@MonoidAlgebra.single ((ActDataV.script D).K) Gate (@DivisionSemiring.toSemiring ((ActDataV.script D).K) (@Semifield.toDivisionSemiring ((ActDataV.script D).K) (@Field.toSemifield ((ActDataV.script D).K)
         ((ActDataV.script D).field)))) (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := D.n
          let q5 := ParamV.lvl u (some i)
          let q6 := ParamV.j u q4 s (some i)
          let q7 := HCoordV u q5 q6
          let q8 := ParamV.k u q4 s
          let q9 := ProdObj q7 (HFin q8)
          have q10 := @ActDataV.nf u D
          have q11 := @ActDataV.gal u D
          let q12 := HMatrix q9 q9 ↥D.K
          have q13 := @ArchKitV.formalOp._proof_1 u _ q10 q11 D.arena J q5 q6 q8 e
          let q14 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u q5 ρ.1.2 × Fin ρ.2) (CoordV u q5 ρ.1.2 × Fin ρ.2) ↥D.K) (fun ρ => J.formal q5 ρ.1.2 ρ.2 e) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
            (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q6) q8) q12 q13
          have q15 := @Op.ofMatrix._proof_1 q9 ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup q14
          let q16 := GermKit.U.standard Type
          have q18 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q6
          let q22 := q6 ^ (u.dim + 1)
          let q25 := HFin q22
          let q27 := HFin q6
          let q30 := HPadV u.dim q6
          let q41 := StationV u q4 s (some i)
          let q42 := ProdObj q41 (ProbeV u q4 s)
          have q43 := @Op.ofMatrix._proof_1 q42 ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup (OMat J i e)
          have q76 := fun (q48 : ShelfModel.Stage) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (fixed (ParamV.Grid u q5)) _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q48) (@Transfer.tr_std q48 Type
            (ParamV.Grid u q5)) :); have q74 := (fun (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q48 q4 q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q49 (@Transfer.Prog.models_empty q48) q50 :);
            have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q18 _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q48) (@Transfer.Prog.rep_read q48 _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s
            (some i))) _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ q4 _ q49 (@Transfer.Prog.models_empty q48) q50))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i_1 => upDy (Nat.cast
            (q49 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q48) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q16 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q48) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q49
            (@Transfer.Prog.models_empty q48) q50 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
            (fun i_1 => upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i))) (@Transfer.Prog.models_empty q48) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _
            (fun ρ => Type) q16 _ q27 _ (fun i_1 => Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i)))) q56 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :);
            have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q30 _ (fun i_1 => Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s
            (some i))) :) q52 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q41 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast
            (q49 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i))) :) (@Transfer.Prog.models_empty q48) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q8 _ (fun i => upDy (Nat.cast (q49 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q48) (@Transfer.Prog.rep_read q48 _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q57) :);
            have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (ProbeV u q4 s) _ (fun i => Fin (upDy (Nat.cast
            (q49 i) * (s * ParamV.L u ^ 2))) :) q65 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (WheelIdx D s (some i)) _ (fun i_1 =>
            (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (q49 i_1) * (s * ParamV.L u ^ 2))) :)
            (@Transfer.Prog.models_empty q48) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (WheelIdx D s (some i)) _ (fun i_1 => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s
            (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (q49 i_1) * (s * ParamV.L u ^ 2))) :) q70 q69 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q71 :); have q73 := (Transfer.Prog.fits _ ((fun ρ => Matrix (CoordV u q5 (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (CoordV u q5 (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s (some i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ => J.formal q5 (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i))) (upDy
            (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) e : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (CoordV u q5 (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (CoordV u q5 (upDy
            (Nat.cast ρ.2 * ParamV.jScale u s (some i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (LeafOp D s (some i)) _ q51 q72 :); (Transfer.doneBase q48 _ q73 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type ℕ) q74 :)
          have q85 := fun (q1 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (fixed (ParamV.Grid u q5)) _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
            (ParamV.Grid u q5)) :); have q83 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i_1 => upDy (Nat.cast
            (q2 i_1) * ParamV.jScale u s (some i))) (@Transfer.Prog.models_empty q1) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
            (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q21) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _
            (fun ρ => Type) q16 _ q25 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q27 _
            (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)))) q26 (@Transfer.Prog.rep_readType q1 _ _ _ _ q21) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :);
            have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q30 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
            (some i))) :) q17 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q7 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast
            (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i))) :) (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
            (s * ParamV.L u ^ 2 :)) _ q19 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q34 :);
            have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (HFin q8) _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q33 q36 :);
            have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q9 _ (fun i_1 => (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
            (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q38 :); have q40 := (Transfer.Prog.models_push _
            (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) q12 _ q14 _ (fun i_1 => J.formal q5 (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i))) (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) e :) q39 (@Transfer.Prog.rep_read q1 _ _ _ _ q12 q13 _
            (@Transfer.Prog.models_push q1 _ _ _ _ q8 _ _ q21 q34)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q41 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
            (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i))) :) (@Transfer.Prog.models_empty q1) q32 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (ProbeV u q4 s) _ (fun i => Fin
            (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q44 q36 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q42 _ (fun i_1 =>
            (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :)
            (@Transfer.Prog.models_empty q1) q46 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q76) _ q77 :); have q79 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (ActDataV.script D).K) (HMatrix q42 q42 (ActDataV.script D).K)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty q42) (OMat J i e) ((fun i_1 => ⟨PUnit.unit, (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
            (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (fun i_1 => J.formal q5 (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
            (some i))) (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) e :) q47 q78 :); have q80 := (Transfer.tr_eq _ _ (ArchKitV.formalOp J q5 q6 q8 e) (Op.ofMatrix (OMat J i e)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q40)
            (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q79) :); have q82 := (Transfer.finish _ _ q80 (fun (q81 : ShelfModel.Sample) => q0 (q2 q81)) :); (Transfer.doneBase q1 _ q82 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :)
          exact Transfer.doneClose _ _ q85); intro capture); rfl,
    raw_mount,raw_mount,← map_mul,← map_mul,← map_mul,← map_sub] at r ⊢
  exact W.turn_low l S (some i) h r

lemma leg (i) (hp : (F.table i).Site P) (a : F.Path i) :
    ∃ b : ℕ → F.Path i, b 0 = F.quiet i ∧ b (2*u.dim) = a ∧
      ∀ n < 2*u.dim, StepV W F.arch l S
        (W.term F l S i P (b n)) (W.term F l S i P (b (n+1))) := by
  cases i with
  | none =>
    refine ⟨fun n => if n = 0 then F.quiet none else a, if_pos rfl,
      if_neg (by have := u.dim_pos; omega), ?_⟩
    rintro (_|n) _
    · exact W.step_fek F _ l S hp a
    · exact .refl
  | some i =>
    obtain ⟨b,h₀,hf,h⟩ := (F.table (some i)).walk rfl (F.calibrated _) hp a
    refine ⟨b,h₀,hf,fun n hn => ?_⟩
    rcases h n hn with e|⟨_,_,h⟩
    · rw [e]; exact .refl
    · exact W.step_ord F _ l S i hp h

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
