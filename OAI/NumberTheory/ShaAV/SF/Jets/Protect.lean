-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Drag

/-!
# Torsion endpoint at an ordinary station

On sufficiently many columns the centered transfer is supported
as for grid translation. Thus after twisting and compensating by a
gate shift we get the untwisted operator — not exactly, but upon
multiplication on the right by a projector of high rank.

Cf. the `drag_ord` lemma in `ShaFiniteness.Jets.Finish` (there for an
exact grid permutation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : Fin u.cap) (t : u.Γ)

def bare : D.script.R :=
  W.raw F (some i) (F.tor (some i) t) (F.quiet (some i))

private abbrev OOp (D : ActDataV u) (s : ℝ) (i : Fin u.cap) :=
  HMatrix (StationV u D.n s (some i)) (StationV u D.n s (some i)) D.K

private def Cleared (E : OOp D s i) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s
    (some i)))) (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)))) ↥D.K) (fun ρ => Matrix.IsDiag
    (delta% ρ.2) ∧ ∀ (x : CoordV u (ParamV.lvl u (some i)) (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s (some i)))) (y : ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s
    (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s
    (some i))) * (delta% ρ.2)) x y ≠ 0 → (delta% y.1).val = (delta% x.1).val + (DFunLike.coe D.arena.iso t).val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)))) (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s
    (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s (some i)))) ↥D.K) (OOp D s i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) E)

variable {ε : ℝ}

include W in
private lemma cleared_exists (hε : 0 < ε) :
    ∃ E : OOp D s i, HTag E 0 ∧ short ε (1 - E) ∧ Cleared F i t E := by
  have hj := W.late (some i) ((F.table (some i)).endpoint rfl hε)
  (suffices q0 : ∀ (capture : ℕ), (∃ (bad : Finset (CoordV u (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s (some i))))), Nat.cast (Finset.card bad) ≤ ε * Nat.cast (Fintype.card (CoordV u (ParamV.lvl u (some i)) (upDy
     (Nat.cast capture * ParamV.jScale u s (some i))))) ∧ ∀ (t : ParamV.Γ u) (x y : CoordV u (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s (some i)))), y ∉ bad → Raw.Table.stem (F.table (some i)) ((F.table
     (some i)).tor t) (upDy (Nat.cast capture * ParamV.jScale u s (some i))) x y ≠ OfNat.ofNat (nat_lit 0) → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val) → ∃ (E : Matrix (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s
     (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) ↥D.K), Tag E (OfNat.ofNat (nat_lit 0)) ∧ Nat.cast (Matrix.rank (OfNat.ofNat (nat_lit 1) - E)) ≤ ε * Nat.cast (Fintype.card
     (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i))))) ∧ Matrix.IsDiag E ∧ ∀ (x : CoordV u
     (ParamV.lvl u (some i)) (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) (y : ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast capture * ParamV.jScale u s (some i))) * E) x y ≠ OfNat.ofNat
     (nat_lit 0) → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q7 := ParamV.lvl u (some i)
      have q8 := ParamV.instNeZeroNatLvl u (some i)
      have q9 := @ActDataV.nf u D
      have q10 := @ActDataV.gal u D
      have q11 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q12 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q11)
      have q13 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q12
      have q14 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q13
      have q15 := @AddCommMagma.to_isCommutative ℝ Real.instAddCommSemigroup.toAddCommMagma
      have q16 := @AddSubgroup.normal_of_isAddCommutative _ _ q15 (AddSubgroup.zmultiples 1)
      let q18 := GermKit.U.standard Type
      let q19 := fixed (ParamV.Grid u q7)
      let q21 := ParamV.j u q4 s (some i)
      have q22 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q21
      let q26 := q21 ^ (u.dim + 1)
      let q29 := HFin q26
      let q31 := HFin q21
      let q34 := HPadV u.dim q21
      let q37 := StationV u q4 s (some i)
      let q56 := HMatrix q37 q37 ↥D.K
      have q60 := @instHIdxProdObj._proof_1 q19 q34 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q7)) instHIdxProdObj
      have q61 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q7) GridV.instFintype
      have q64 := @instHIdxProdObj._proof_1 q29 q31 (instHIdxHFin q26) (instHIdxHFin q21)
      have q71 := @SubringClass.addSubgroupClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q11)
      have q72 := @SubsemiringClass.addSubmonoidWithOneClass _ _ _ _ q12
      have q73 := @AddSubmonoidWithOneClass.toOneMemClass _ _ _ _ q72
      have q75 := @HMatrix.instOneElOfZero._proof_1 q37 ↥D.K instHIdxProdObj (ZeroMemClass.zero D.K) (OneMemClass.one D.K)
      have q76 := @instHIdxProdObj._proof_2 q19 q34 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q7)) instHIdxProdObj
      have q77 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (ParamV.Grid u q7) (fun a b => Subtype.instDecidableEq a b)
      have q80 := @instHIdxProdObj._proof_2 q29 q31 (instHIdxHFin q26) (instHIdxHFin q21)
      have q102 := fun (q1 : ShelfModel.Stage) => have q100 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q98 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample), ∃ bad, Nat.cast (Finset.card bad) ≤ ε * Nat.cast
        (Fintype.card (CoordV u q7 (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i))))) ∧ ∀ (t : ParamV.Γ u) (x y : CoordV u q7 (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)))), y ∉ bad → Raw.Table.stem
        (F.table (some i)) ((F.table (some i)).tor t) (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i))) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val) => have q17 := (@Transfer.tr_std q5.stage Type
        (ParamV.Grid u q7) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q19 _ (fun i => ParamV.Grid u q7) (@Transfer.Prog.models_empty q5.stage) q17 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i))) (@Transfer.Prog.models_empty q5.stage) q24 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q29 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s (some i)))) q30 (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q18 _ q34 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i))) :) q20 q33 :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q37 _ (fun i_1 => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i))) :) (@Transfer.Prog.models_empty q5.stage) q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q18 _ q37 _ (fun i_1 => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i))) :) q38 q36 :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q39 :); have q94 := (fun (q41 : Obj.El (OOp D s i)) (q42 : Reidx q5.stage) (q43 : ((i_1 : ShelfModel.Sample) → Matrix (ParamV.Grid u q7 × Fin (upDy
        (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run
        (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)))) ↥D.K :)) (q44 : Rep q42.stage q41 q43) => have q45 := (@Transfer.tr_std q42.stage Type
        (ParamV.Grid u q7) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q19 _ (fun i => ParamV.Grid u q7) (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q21 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i))) (@Transfer.Prog.models_empty q42.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q42))) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i_1 =>
        upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q42.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q47) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q29 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q42.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)))) q50
        (@Transfer.Prog.rep_readType _ _ _ _ _ q47) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q34 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i))) :) q46 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q37 _ (fun i_1 => ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i))) :) (@Transfer.Prog.models_empty q42.stage) q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) q56 _ q41 _ q43 q55 q44 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q57 (@Transfer.tr_std q42.stage ℝ 0) :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q58 :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ q61 _ (@Transfer.Prog.models_empty q42.stage) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q19) _ idxFin _ (fun i => inferInstance) q53 q62 :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q26) _ q48 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q29) _ idxFin _ (fun i_1 => inferInstance) q51 q65 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q21) _ q47 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q31) _ idxFin _ (fun i_1 => inferInstance) q66 q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q34) _ idxFin _ (fun i_1 => inferInstance) q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q68) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.2) (FintObj q37) _ idxFin _ (fun i_1 => inferInstance) q55 (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q69) :); have q74 := (@HMatrix.instSubEl._proof_1 q37 q37 ↥D.K AddSubgroupClass.sub 1 q41 :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q77 _ (@Transfer.Prog.models_empty q42.stage) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q19) _ idxDec _ (fun i => inferInstance) q53 q78 :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q26) _ q48 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q29) _ idxDec _ (fun i_1 => inferInstance) q51 q81 :);
        have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q21) _ q47 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q31) _ idxDec _ (fun i_1 => inferInstance) q82 q83 :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q34) _ idxDec _ (fun i_1 => inferInstance) q79 (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q84) :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) (DecEqObj q37) _ idxDec _ (fun i_1 => inferInstance) q55 (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q85) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q18 _ q37 _ (fun i_1 => ParamV.Grid u q7 × Fin (upDy
        (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q42.run i_1))) * ParamV.jScale u s (some i))) :) q55 q54 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) q56 _ 1 _ (fun i_1 => 1) q87 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q86) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ↥D.K) q56 _ q41 _ q43 q88 q44 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ↥D.K) q56 _ (1 - q41) _ (fun i_1 => 1 - q43 i_1) q70 (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q89) :); have q91 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) => @LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank ρ.1.1.2 ρ.1.1.2 ↥D.K ρ.1.2 _ ρ.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _
        (@Fintype.card ρ.1.1.2 ρ.1.2)))) _ _ q90 :); have q92 := (Transfer.Prog.tr_readProp _ ((fun ρ => Matrix.IsDiag ρ.2 ∧ ∀ (x : CoordV u q7 (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s (some i)))) (y : ParamV.Grid u q7 × Fin (upDy
        (Nat.cast ρ.1.2 * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s
        (some i))) * ρ.2) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) ↥D.K → Prop :)) :) _ _
        (@Transfer.Prog.models_push _ _ _ _ _ q41 _ q43 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q42)) q44) :); have q93 := (Transfer.tr_and
        (short ε (1 - q41)) (Cleared F i t q41) _ _ q91 q92 :); (Transfer.tr_and (HTag q41 0) _ _ _ q59 q93 :) :); have q95 := (Transfer.tr_ex (OOp D s i) _ (fun E => HTag E 0 ∧ short ε (1 - E) ∧ Cleared F i t E) ((fun i_1 E =>
        Tag E 0 ∧ Nat.cast (Matrix.rank (1 - E)) ≤ ε * Nat.cast (Fintype.card (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s
        (some i))))) ∧ Matrix.IsDiag E ∧ ∀ (x : CoordV u q7 (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)))) (y : ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s
        (some i))) * E) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val : ((i_1 : ShelfModel.Sample) → Matrix (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)))) (ParamV.Grid u q7 × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s
        (some i)))) ↥D.K → Prop :)) :) q40 q94 :); have q97 := (Transfer.finish _ _ q95 (fun (q96 : ShelfModel.Sample) => q0 _ (q6 q96)) :); (Transfer.doneBase q5.stage _ q97 :) :); (Transfer.dischargeProof _ _ _ hj _
        (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q100 :)
      exact Transfer.doneClose _ _ q102); clear hj; intro capture hj)
  obtain ⟨bad,hb,h⟩ := hj
  refine ⟨Matrix.diagonal (fun x => if x ∈ bad then 0 else 1), ?_, ?_,
    Matrix.isDiag_diagonal _,fun x y ne => ?_⟩
  · refine ⟨_,WFinite.zero,fun w => le_rfl,asum_zero.le,fun w x y => ?_⟩
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  · rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.rank_diagonal]
    convert hb using 2
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by by_cases hx : x ∈ bad <;> simp [hx])
  · rw [Matrix.mul_diagonal] at ne
    split at ne
    · exact (ne (mul_zero _)).elim
    exact h t x y ‹_› (left_ne_zero_of_mul ne)

lemma bare_plain : Plain D.n (W.station (some i)) (W.bare F i t) :=
  let h := F.site_t (some i) t
  ⟨W.raw_station F _ h, W.raw_pure .., W.raw_rat F _ h _, W.raw_unit F _ _ h⟩

lemma drag_rat (j : u.Index) : (W.drag F l S j t).Rat D.n :=
  (W.term_rat F l S j (F.site_t j t) _).mul (Op.rat_gate _)

lemma drag_on : OnPort (W.station (some i)) (W.drag F l S (some i) t) := by
  rw [drag,term,bend_inv]
  exact ((OnPort.mul ⟨_,rfl⟩ (W.bare_plain F i t).onPort).mul
    (W.bend_station ..)).mul (OnPort.gate _)

set_option maxHeartbeats 4000000 in
lemma drag_protected (hε : 0 < ε) :
    ∃ P : D.script.R, OnPort (W.station (some i)) P ∧ P.Pure ∧ P.Rat D.n ∧
      (1 - P).rank ≤ ε ∧
      W.drag F l S (some i) t * P = W.bare F i t * P := by
  obtain ⟨E,ht,hs,he⟩ := cleared_exists W F i t hε
  let P := mount D.script (W.station (some i)) E
  have pure : P.Pure := mount_pure
  refine ⟨P,mount_on,pure,ht.rat (by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      have q6 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 0 (hnatCast D.n))) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (hnatCast D.n) q1 rfl
                                      exact byContradiction q6)) _,?_,?_⟩
  · convert mount_rank (p := W.station (some i)) hs hε.le using 2
    rw [map_sub,map_one]
  have fix : W.turn l S (some i) P = P := by
    refine W.turn_fixed l S (some i) pure (fun _ _ _ ne => ?_)
    unfold P at ne
    rw [mount_coeff ne] at ne
    (suffices q0 : ∀ (capture : ℕ) (E : Matrix (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) (ParamV.Grid u
       (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) ↥D.K), (Matrix.IsDiag E ∧ ∀ (x : CoordV u (ParamV.lvl u (some i)) (upDy
       (Nat.cast capture * ParamV.jScale u s (some i)))) (y : ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s
       (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast capture * ParamV.jScale u s (some i))) * E) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val) → ∀ (capture_1 : Type)
       (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i))))) (x x_1 : capture_1), ¬E
       (capture_2.get x) (capture_2.get x_1) = 0 → (capture_2.get x).1 = (capture_2.get x_1).1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _
        let q4 := D.n
        let q5 := ParamV.lvl u (some i)
        let q6 := GermKit.U.standard Type
        let q7 := fixed (ParamV.Grid u q5)
        let q9 := ParamV.j u q4 s (some i)
        have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
        let q14 := q9 ^ (u.dim + 1)
        let q17 := HFin q14
        let q19 := HFin q9
        let q22 := HPadV u.dim q9
        let q25 := StationV u q4 s (some i)
        have q32 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q33 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q32)
        have q34 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q33
        have q35 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q34
        have q36 := ParamV.instNeZeroNatLvl u (some i)
        have q37 := @ActDataV.nf u D
        have q38 := @ActDataV.gal u D
        have q39 := @AddCommMagma.to_isCommutative ℝ Real.instAddCommSemigroup.toAddCommMagma
        have q40 := @AddSubgroup.normal_of_isAddCommutative _ _ q39 (AddSubgroup.zmultiples 1)
        let q46 := D.S
        let q65 := HP q46 q25
        let q66 := station W (some i)
        let q70 := (ActDataV.script D).S
        let q74 := hpGet q66
        let q75 := ieval q74 qi1
        let q76 := ieval q74 qi2
        have q77 := @HMatrix.entry._proof_1 q25 q25 ((ActDataV.script D).K) E q75 q76
        let q111 := hpGet q66
        let q112 := ieval q111 qi1
        let q133 := ProdObj q7 q22
        let q136 := ieval q111 qi2
        have q158 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u q5)) :);
          have q156 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)))
          (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast
          (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
          (some i)))) q18 (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin
          (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i))) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
          (some i))) :) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s
          (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s (some i))) :) q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q27 :); have q155 := (fun (q29 : Reidx q1)
          (q30 : ((i_1 : ShelfModel.Sample) → Matrix (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s (some i))))
          (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s (some i)))) ↥D.K :)) (q31 : Rep q29.stage E q30) =>
          have q41 := (Transfer.Prog.tr_readProp _ ((fun ρ => Matrix.IsDiag ρ.2 ∧ ∀ (x : CoordV u q5 (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s (some i)))) (y : ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s
          (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s
          (some i))) * ρ.2) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) (ParamV.Grid u q5 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s (some i)))) ↥D.K → Prop :)) :) _ _
          (@Transfer.Prog.models_push _ _ _ _ _ E _ q30 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q29)) q31) :); have q154 := (fun (q42 : Reidx q29.stage)
          (q43 : (∀ (i_1 : ShelfModel.Sample), Matrix.IsDiag (q30 (q42.run i_1)) ∧ ∀ (x : CoordV u q5 (upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i)))) (y : ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run
          (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast (q2
          (q29.run (q42.run i_1))) * ParamV.jScale u s (some i))) * q30 (q42.run i_1)) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val :)) => have q48 := (@Transfer.tr_std q42.stage Type (ParamV.Grid u q5) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q42.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
          (q29.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q29) q42) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i))) (@Transfer.Prog.models_empty q42.stage) q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q42.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q52) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q29.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q42.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q29.run (q42.run i_1))) * ParamV.jScale u s (some i)))) q55 (@Transfer.Prog.rep_readType _ _ _ _ _ q52) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i))) :) q49 q57 :);
          have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q152 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q42.stage q46 q44) => have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q46 _ q44 (@Transfer.Prog.models_empty q42.stage) q45 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run
          (q42.run i_1))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run i_1))) * ParamV.jScale u s (some i))) :) q47 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Port ρ.1.2 ρ.2) _ _ q60 :); have q151 := (fun (q62 : Reidx q42.stage) (q63 : ((i_1 : ShelfModel.Sample) → Port (q44 (q62.run i_1)) (ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run i_1)))) * ParamV.jScale u s
          (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run i_1)))) * ParamV.jScale u s (some i)))) :)) (q64 : Rep q62.stage q66 q63) => have q149 := (fun (q67 : Reidx q62.stage)
          (q68 : (i : ShelfModel.Sample) → q44 (q62.run (q67.run i))) (q69 : Rep q67.stage qi1 q68) => have q147 := (fun (q71 : Reidx q67.stage) (q72 : (i : ShelfModel.Sample) → q44 (q62.run (q67.run (q71.run i))))
          (q73 : Rep q71.stage qi2 q72) => have q78 := (@Transfer.tr_std q71.stage Type (ParamV.Grid u q5) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5)
          (@Transfer.Prog.models_empty q71.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q29.run (q42.run (q62.run (q67.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage)
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q29) q42) q62) q67) q71) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q80 :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)))
          (@Transfer.Prog.models_empty q71.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s
          (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q82) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q71.stage) q84 :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)))) q85
          (@Transfer.Prog.rep_readType _ _ _ _ _ q82) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i))) :) q79 q87 :);
          have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run
          (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i))) :)
          (@Transfer.Prog.models_empty q71.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run
          (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i))) :) q90 q89 :); have q92 := (Rep.reidx
          (@Rep.reidx _ _ _ E _ (@Rep.reidx _ _ _ E _ (@Rep.reidx _ _ _ E q30 q31 q42) q62) q67) q71 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q25 q25
          (ActDataV.script D).K) _ E _ (fun i => q30 (q42.run (q62.run (q67.run (q71.run i))))) q91 q92 :); have q94 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q62) q67) q71 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q70 _ (fun i => q44 (q62.run (q67.run (q71.run i)))) (@Transfer.Prog.models_empty q71.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast
          (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i))) :) q95 q89 :);
          have q97 := (Rep.reidx (@Rep.reidx _ q65 _ q66 q63 q64 q67) q71 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q70 q25) _ q66 _ (fun i => q63 (q67.run (q71.run i))) q96 q97 :);
          have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q70 q25 q66) _ q98 :); have q100 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q70 q25)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q70) q25) q74 ((fun i_1 => ⟨⟨PUnit.unit, q44 (q62.run (q67.run
          (q71.run i_1)))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run
          (q71.run i_1)))))) * ParamV.jScale u s (some i)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q63 (q67.run (q71.run i_1))).get) q96 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q70 _ qi1 _ (fun i => q68 (q71.run i)) q100 (Rep.reidx q69 q71) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q70 q25 q74 qi1) _ q101 :); have q103 := (@Transfer.Prog.models_push q71.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)
          (HMatrix q25 q25 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q25) E) q75 ((fun i_1 =>
          ⟨⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run
          (q71.run i_1)))))) * ParamV.jScale u s (some i)))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run
          (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)))⟩, q30 (q42.run (q62.run (q67.run (q71.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
          (ActDataV.script D).K)) :) (fun i_1 => (q63 (q67.run (q71.run i_1))).get (q68 (q71.run i_1))) q93 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q70 _ qi2 _ q72 q100 q73 :);
          have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q70 q25 q74 qi2) _ q104 :); have q106 := (@Transfer.Prog.models_push q71.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
          (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q25 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q25 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q25 q25 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q25) E) q75) q76 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run
          (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run
          (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run i_1)))))) * ParamV.jScale u s (some i)))⟩, q30 (q42.run (q62.run
          (q67.run (q71.run i_1))))⟩, (q63 (q67.run (q71.run i_1))).get (q68 (q71.run i_1))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i_1 => (q63
          (q67.run (q71.run i_1))).get (q72 i_1)) q103 q105 :); have q107 := (@Transfer.tr_std q71.stage ((ActDataV.script D).K) 0 :); have q108 := (Transfer.tr_eq _ _ (HMatrix.entry E q75 q76) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q106) q107 :); have q145 := (fun (q109 : Reidx q71.stage) (q110 : ∀ (i_1 : ShelfModel.Sample), ¬q30 (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))) ((q63 (q67.run (q71.run
          (q109.run i_1)))).get (q68 (q71.run (q109.run i_1)))) ((q63 (q67.run (q71.run (q109.run i_1)))).get (q72 (q109.run i_1))) = 0) => have q113 := (@Transfer.tr_std q109.stage Type (ParamV.Grid u q5) :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => ParamV.Grid u q5) (@Transfer.Prog.models_empty q109.stage) q113 :); have q115 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q29) q42) q62) q67) q71) q109 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i)))))))
          (@Transfer.Prog.models_empty q109.stage) q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s (some i))) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _
          (fun i_1 => upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i))) (@Transfer.Prog.models_empty q109.stage) q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q109.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q118) :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q109.stage) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)))) q121 (@Transfer.Prog.rep_readType _ _ _ _ _ q118) :);
          have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run
          (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i))) :) q114 q123 :);
          have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q46 _ (fun i => q44 (q62.run (q67.run (q71.run (q109.run i))))) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx q94 q109) :);
          have q126 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q124 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run
          (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i))) :) q125 q126 :);
          have q128 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q65 _ q66 _ (fun i => q63 (q67.run (q71.run (q109.run i)))) q127 (Rep.reidx q97 q109) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hpGet._proof_1 q46 q25 q66) _ q128 :); have q130 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q46 q25) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q46) q25) q111 ((fun i_1 => ⟨⟨PUnit.unit, q44 (q62.run (q67.run (q71.run (q109.run i_1))))⟩, ParamV.Grid u q5 × Fin (upDy (Nat.cast (q2 (q29.run
          (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s
          (some i)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q63 (q67.run (q71.run (q109.run i_1)))).get) q127 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q46 _ qi1 _ (fun i =>
          q68 (q71.run (q109.run i))) q130 (Rep.reidx (Rep.reidx q69 q71) q109) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q46 q25 q111 qi1) _ q131 :); have q134 := (@Transfer.Prog.models_push q109.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q133 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q22) q112 ((fun i_1 =>
          ⟨⟨PUnit.unit, ParamV.Grid u q5⟩, Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run
          (q71.run (q109.run i_1))))))) * ParamV.jScale u s (some i)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q63 (q67.run (q71.run (q109.run i_1)))).get (q68 (q71.run (q109.run i_1)))) q124 q132 :);
          have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q22 q112) _ q134 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q46 q25 q111 qi2) _ (@Transfer.Prog.models_push _ _ _ q46 _ qi2 _ _ q130
          (@Rep.reidx _ q70 _ qi2 q72 q73 q109)) :); have q138 := (@Transfer.Prog.models_push q109.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q133 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q22) q136 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u q5⟩, Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run
          (q109.run i_1))))))) * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q42.run (q62.run (q67.run (q71.run (q109.run i_1))))))) * ParamV.jScale u s
          (some i)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q63 (q67.run (q71.run (q109.run i_1)))).get (q72 (q109.run i_1))) q124 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ifst._proof_1 q7 q22 q136) _ q138 :); have q140 := (Transfer.tr_eq _ _ (ifst q112) (ifst q136) _ _ q135 q139 :); have q143 := (fun (q141 : ShelfModel.Sample) => have q142 := (q43 (q62.run (q67.run (q71.run (q109.run q141)))) :);
          (q0 _ _ q142 _ _ _ _ (q110 q141) :) :); (Transfer.doneBase q109.stage _ (Transfer.finish _ _ q140 q143) :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_not _ _ q108) q145 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
          (Rep.reidx q45 q62) q67) q147 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q45 q62) q149 :) :); (Transfer.discharge _ _ q65 _ _ q61 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42.stage
          (Type 1) Type) q152 :) :); (Transfer.dischargeProof _ _ _ he _ q41 q154 :) :); (Transfer.discharge _ _ (OOp D s i) _ _ q28 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q156 :)
        exact Transfer.doneClose _ _ q158); rename_i qc2 qc1 _; clear E ht hs he P pure qc2 qc1 ne; intro capture E he capture capture _ _ ne)
    exact congrArg Prod.fst (by_contra fun h => ne (he.1 h))
  let f := fun m => S.β (some i) m • t
  have twist :
      W.turn l S (some i) (W.bare F i t * P) = W.bare F i t * P * Op.gate (l.shift f) := by
    apply W.turn_shift l S (some i) ((W.bare_plain F i t).pure.mul pure)
    intro x y g ne
    unfold P bare at ne
    rw [W.raw_center F _ (F.site_t _ t), ← map_mul] at ne
    rw [mount_coeff ne] at ne
    (suffices q0 : ∀ (capture : ℕ) (E : Matrix (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) (ParamV.Grid u
       (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))) ↥D.K), (Matrix.IsDiag E ∧ ∀ (x : CoordV u (ParamV.lvl u (some i)) (upDy
       (Nat.cast capture * ParamV.jScale u s (some i)))) (y : ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s
       (some i)))), (Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast capture * ParamV.jScale u s (some i))) * E) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val) → ∀ (capture_1 : Type)
       (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u (some i)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s (some i)))))
       (x y : capture_1), ¬(Raw.Table.stem (F.table (some i)) (Raw.Factory.tor F (some i) t) (upDy (Nat.cast capture * ParamV.jScale u s (some i))) * E) (capture_2.get x) (capture_2.get y) = 0 → SwitchV.gatesV S l (some i)
       (capture_2.get y).1 = SwitchV.gatesV S l (some i) (capture_2.get x).1 * LayoutV.shift l f from (by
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
        have q33 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q34 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q33)
        have q35 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q34
        have q36 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q35
        have q37 := ParamV.instNeZeroNatLvl u q5
        have q38 := @ActDataV.nf u D
        have q39 := @ActDataV.gal u D
        have q40 := @AddCommMagma.to_isCommutative ℝ Real.instAddCommSemigroup.toAddCommMagma
        have q41 := @AddSubgroup.normal_of_isAddCommutative _ _ q40 (AddSubgroup.zmultiples 1)
        let q65 := HP D.S q26
        let q66 := station W q5
        let q70 := (ActDataV.script D).S
        let q74 := HMatrix q26 q26 (ActDataV.script D).K
        let q75 : (Obj.El (HMatrix q26 q26 ↥D.K)) := shaft F q5 (Raw.Factory.tor F q5 t)
        let q76 := q75 * E
        let q77 := hpGet q66
        let q78 := ieval q77 x
        let q79 := ieval q77 y
        have q80 := @HMatrix.entry._proof_1 q26 q26 ((ActDataV.script D).K) q76 q78 q79
        have q95 := @HMatrix.mul._proof_1 q26 q26 q26 ((ActDataV.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring instHIdxProdObj q75 E
        have q96 := @instHIdxProdObj._proof_1 q8 q23 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u q6)) instHIdxProdObj
        have q97 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u q6) GridV.instFintype
        have q100 := @instHIdxProdObj._proof_1 q18 q20 (instHIdxHFin q15) (instHIdxHFin q10)
        have q108 := @shaft._proof_1 u D s F q5 (Raw.Factory.tor F q5 t)
        have q156 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => ParamV.Grid u q6) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (ParamV.Grid u q6)) :);
          have q154 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 q4 (ParamV.jScale u s q5)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) (@Transfer.Prog.models_empty q1) q13 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :);
          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q1) q17 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q20 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5))) q19 (@Transfer.Prog.rep_readType q1 _ _ _ _ q14) :);
          have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) q9 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i =>
          ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.models_push _
          (fun ρ => Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s q5)) :) q27 q25 :);
          have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q28 :); have q153 := (fun (q30 : Reidx q1) (q31 : ((i : ShelfModel.Sample) → Matrix (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2
          (q30.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run i)) * ParamV.jScale u s q5))) (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run i)) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q30.run i)) * ParamV.jScale u s q5))) ↥D.K :)) (q32 : Rep q30.stage E q31) => have q42 := (Transfer.Prog.tr_readProp _ ((fun ρ => Matrix.IsDiag ρ.2 ∧ ∀ (x : CoordV u q6 (upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s q5))) (y : ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5))), (Raw.Table.stem (F.table q5)
          (Raw.Factory.tor F q5 t) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5)) * ρ.2) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix (ParamV.Grid u q6 × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5))) (ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s q5))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ E _ q31 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ _ q2 q3 q30)) q32) :); have q152 := (fun (q43 : Reidx q30.stage) (q44 : (∀ (i : ShelfModel.Sample), Matrix.IsDiag (q31 (q43.run i)) ∧ ∀ (x : CoordV u q6 (upDy (Nat.cast (q2 (q30.run
          (q43.run i))) * ParamV.jScale u s q5))) (y : ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run
          (q43.run i))) * ParamV.jScale u s q5))), (Raw.Table.stem (F.table q5) (Raw.Factory.tor F q5 t) (upDy (Nat.cast (q2 (q30.run (q43.run i))) * ParamV.jScale u s q5)) * q31
          (q43.run i)) x y ≠ 0 → y.1.val = x.1.val + (DFunLike.coe D.arena.iso t).val :)) => have q48 := (@Transfer.tr_std q43.stage Type (ParamV.Grid u q6) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i =>
          ParamV.Grid u q6) (@Transfer.Prog.models_empty q43.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q30.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx
          (Rep.reidx q3 q30) q43) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s q5)) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => upDy (Nat.cast (q2
          (q30.run (q43.run i))) * ParamV.jScale u s q5)) (@Transfer.Prog.models_empty q43.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 (q30.run
          (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q43.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q52) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Fin (upDy (Nat.cast (q2 (q30.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q43.stage) q54 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q20 _ (fun i => Fin (upDy (Nat.cast (q2 (q30.run (q43.run i))) * ParamV.jScale u s q5))) q55 (@Transfer.Prog.rep_readType _ _ _ _ _ q52) :);
          have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q30.run
          (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run i))) * ParamV.jScale u s q5)) :) q49 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :);
          have q150 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q43.stage D.S q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ D.S _ q45 (@Transfer.Prog.models_empty q43.stage) q46 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run i))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run
          (q43.run i))) * ParamV.jScale u s q5)) :) q47 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q60 :); have q149 := (fun (q62 : Reidx q43.stage) (q63 : ((i : ShelfModel.Sample) → Port (q45
          (q62.run i)) (ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run i)))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run i)))) * ParamV.jScale u s q5))) :))
          (q64 : Rep q62.stage q66 q63) => have q147 := (fun (q67 : Reidx q62.stage) (q68 : (i : ShelfModel.Sample) → q45 (q62.run (q67.run i))) (q69 : Rep q67.stage x q68) => have q145 := (fun (q71 : Reidx q67.stage)
          (q72 : (i : ShelfModel.Sample) → q45 (q62.run (q67.run (q71.run i)))) (q73 : Rep q71.stage y q72) => have q81 := (@Transfer.tr_std q71.stage Type (ParamV.Grid u q6) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q8 _ (fun i => ParamV.Grid u q6) (@Transfer.Prog.models_empty q71.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q30.run (q43.run (q62.run (q67.run (q71.run i))))))
          (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q30) q43) q62) q67) q71) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (ParamV.jScale u s q5)) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))
          (@Transfer.Prog.models_empty q71.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q85) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q86 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) :)
          (@Transfer.Prog.models_empty q71.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q20 _ (fun i => Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5))) q88 (@Transfer.Prog.rep_readType _ _ _ _ _ q85) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q23 _ (fun i => Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5)) :) q82 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i =>
          ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5)) :) (@Transfer.Prog.models_empty q71.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run
          (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5)) :) q93 q92 :);
          have q98 := (Transfer.Prog.rep_read _ _ _ _ _ q97 _ (@Transfer.Prog.models_empty q71.stage) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q8) _ idxFin _ (fun i => inferInstance) q91 q98 :);
          have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q15) _ q86 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q18) _ idxFin _ (fun i => inferInstance) q89 q101 :);
          have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 q10) _ q85 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q20) _ idxFin _ (fun i => inferInstance) q102 q103 :);
          have q105 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q23) _ idxFin _ (fun i => inferInstance) q99 (Transfer.Prog.rep_read _ _ _ _ _ q100 _ q104) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5)) :) q94 q92 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q26) _ idxFin _ (fun i => inferInstance) q106 (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q105) :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q30) q43) q62) q67) q71) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q109 :); have q111 := (@Transfer.Prog.models_push q71.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q74 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2)
          (FintObj q26) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q7 Transfer.Prog.empty q26) q26) q26) idxFin) q75 ((fun i => ⟨⟨⟨⟨PUnit.unit, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run
          (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5))⟩, inferInstance⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)) :) (fun i => Raw.Table.stem (F.table q5) (Raw.Factory.tor F q5 t) (upDy
          (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))) q107 q110 :); have q112 := (Rep.reidx (@Rep.reidx _ _ _ E _ (@Rep.reidx _ _ _ E _ (@Rep.reidx _ _ _ E q31 q32 q43) q62) q67) q71 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q74 _ E _ (fun i => q31 (q43.run (q62.run (q67.run (q71.run i))))) q111 q112 :);
          have q114 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q74 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q26) q26) q76 ((fun i => ⟨⟨PUnit.unit, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run
          (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => Raw.Table.stem (F.table q5) (Raw.Factory.tor F q5 t) (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5)) * q31 (q43.run (q62.run (q67.run (q71.run i))))) q94 (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q113) :); have q115 := (Rep.reidx (Rep.reidx (Rep.reidx q46 q62) q67) q71 :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q70 _ (fun i => q45 (q62.run (q67.run (q71.run i)))) (@Transfer.Prog.models_empty q71.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q7 _ q26 _ (fun i => ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5)) :) q116 q92 :); have q118 := (Rep.reidx (@Rep.reidx _ q65 _ q66 q63 q64 q67) q71 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP q70 q26) _ q66 _ (fun i => q63
          (q67.run (q71.run i))) q117 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q70 q26 q66) _ q119 :); have q121 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr q70 q26) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q70) q26) q77 ((fun i => ⟨⟨PUnit.unit, q45 (q62.run (q67.run
          (q71.run i)))⟩, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q63 (q67.run (q71.run i))).get) q117 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q70 _ x _ (fun i => q68 (q71.run i)) q121 (Rep.reidx q69 q71) :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q70 q26 q77 x) _ q122 :); have q124 := (@Transfer.Prog.models_push q71.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q74
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q26) q26) q76) q78 ((fun i => ⟨⟨⟨PUnit.unit, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run
          (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, ParamV.Grid u q6 × Fin (upDy (Nat.cast
          (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, Raw.Table.stem (F.table q5)
          (Raw.Factory.tor F q5 t) (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5)) * q31 (q43.run (q62.run (q67.run
          (q71.run i))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) (fun i => (q63 (q67.run (q71.run i))).get (q68 (q71.run i))) q114 q123 :);
          have q125 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q70 _ y _ q72 q121 q73 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q70 q26 q77 y) _ q125 :); have q127 := (@Transfer.Prog.models_push q71.stage
          ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q26 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)
          (fun ρ => ρ.1.1.2) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) q74 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty q26) q26) q76) q78) q79 ((fun i => ⟨⟨⟨⟨PUnit.unit, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run
          (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, ParamV.Grid u q6 × Fin (upDy (Nat.cast (q2 (q30.run (q43.run
          (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5))⟩, Raw.Table.stem (F.table q5)
          (Raw.Factory.tor F q5 t) (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run i)))))) * ParamV.jScale u s q5)) * q31 (q43.run (q62.run (q67.run (q71.run i))))⟩, (q63 (q67.run (q71.run i))).get (q68
          (q71.run i))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i => (q63 (q67.run (q71.run i))).get (q72 i)) q124 q126 :);
          have q128 := (@Transfer.tr_std q71.stage ((ActDataV.script D).K) 0 :); have q129 := (Transfer.tr_eq _ _ (HMatrix.entry q76 q78 q79) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q127) q128 :); have q143 := (fun
          (q130 : Reidx q71.stage) (q131 : ∀ (i : ShelfModel.Sample), ¬(Raw.Table.stem (F.table q5) (Raw.Factory.tor F q5 t) (upDy (Nat.cast (q2 (q30.run (q43.run (q62.run (q67.run (q71.run (q130.run i))))))) * ParamV.jScale u s q5)) * q31
          (q43.run (q62.run (q67.run (q71.run (q130.run i)))))) ((q63 (q67.run (q71.run (q130.run i)))).get (q68 (q71.run (q130.run i)))) ((q63 (q67.run (q71.run (q130.run i)))).get (q72 (q130.run i))) = 0) => have q132 := (Rep.reidx
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q30) q43) q62) q67) q71) q130 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q30.run (q43.run
          (q62.run (q67.run (q71.run (q130.run i))))))) (@Transfer.Prog.models_empty q130.stage) q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ D.S _ (fun i => q45 (q62.run (q67.run (q71.run (q130.run i))))) q133
          (Rep.reidx q115 q130) :); have q135 := (Transfer.Prog.models_push _ ((fun ρ => Port ρ.2 (ParamV.Grid u q6 × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s q5) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.1.2 * ParamV.jScale u s q5))) : ((_ : (_ : PUnit.{1}) × ℕ) × Type → Type)) :) q65 _ q66 _ (fun i => q63 (q67.run (q71.run (q130.run i)))) q134 (@Rep.reidx _ q65 _ q66 _ q118 q130) :);
          have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q70 _ y _ (fun i => q72 (q130.run i)) q135 (Rep.reidx q73 q130) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q70 _ x _ (fun i => q68 (q71.run
          (q130.run i))) q136 (Rep.reidx (Rep.reidx q69 q71) q130) :); have q138 := (Transfer.Prog.tr_readProp _ (fun ρ => SwitchV.gatesV S l q5 (ρ.1.1.2.get ρ.1.2).1 = SwitchV.gatesV S l q5
          (ρ.1.1.2.get ρ.2).1 * LayoutV.shift l f) _ _ q137 :); have q141 := (fun (q139 : ShelfModel.Sample) => have q140 := (q44 (q62.run (q67.run (q71.run (q130.run q139)))) :); (q0 _ _ q140 _ _ _ _ (q131 q139) :) :);
          (Transfer.doneBase q130.stage _ (Transfer.finish _ _ q138 q141) :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_not _ _ q129) q143 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q46 q62) q67) q145 :) :);
          (Transfer.discharge _ _ _ _ _ (Rep.reidx q46 q62) q147 :) :); (Transfer.discharge _ _ q65 _ _ q61 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage (Type 1) Type) q150 :) :);
          (Transfer.dischargeProof _ _ _ he _ q42 q152 :) :); (Transfer.discharge _ _ (OOp D s i) _ _ q29 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q154 :)
        exact Transfer.doneClose _ _ q156); clear E ht hs he P pure fix x y ne; intro capture E he capture capture x y ne)
    let k := GridV.inc (dim := u.dim) (u.lvl_dvd (some i))
    have e := he.2 _ _ ne
    replace e : k _ = k _ + D.arena.iso t := Subtype.ext e
    rw [SwitchV.gatesV,gatesV,gatesV,e, ← l.shift_add]
    refine congrArg _ (funext fun m => ?_)
    rw [map_add,AddEquiv.symm_apply_apply,smul_add]; rfl
  rw [map_mul,bare,turn_raw,fix] at twist
  rw [drag,(pure.commute _).symm.right_comm,twist,mul_assoc, ← Op.gate_mul,
    ← l.shift_add, show (fun m => -_) = -f from rfl,add_neg_cancel,l.shift_zero,Op.gate_one,mul_one]
  rfl

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
