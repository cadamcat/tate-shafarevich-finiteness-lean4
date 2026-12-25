-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic

/-!
# Spectator ports for switch matrices

A pool of fresh factors, one per term index, each for a grid and jets.
We always combine it with a common probe (series column).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Pas EC Growth

section
variable (u : Param)

def jStd (n : ℕ) (s : ℝ) (i : u.Index) := upDy (n * u.jScale s i)

def kStd (n : ℕ) (s : ℝ) := upDy (n * (s * u.L ^ 2))

abbrev Relay (n : ℕ) (s : ℝ) (i : u.Index) :=
  Coord (u.lvl i) (jStd u n s i)

abbrev PoolStd (n : ℕ) (s : ℝ) := ∀ i : u.Index, Relay u n s i

variable (n : ℕˢ) (s : ℝ)

abbrev Station (i : u.Index) := HCoord (u.lvl i) (u.j n s i)

abbrev Probe := HFin (u.k n s)

def Pool : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => PoolStd u (delta% ρ.2) s) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)

open Classical in
instance : HIdx (Pool u n s) := ⟨(@Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fintype (PoolStd u (delta% ρ.2) s)) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @inferInstance (Fintype (PoolStd u (delta% ρ.2) s)) (@Pi.instFintype (Param.Index u)
  (Relay u (delta% ρ.2) s) _ _ (fun (a : Param.Index u) => @instFintypeProd (Grid (Param.lvl u a)) (Fin (jStd u (delta% ρ.2) s a)) (@Grid.instFintype (Param.lvl u a) (((fun hpb0 => (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      exact Param.instNeZeroNatLvl u hpb0))) : ∀ (a : Param.Index u), NeZero (Param.lvl u a)) a)) _))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (FintObj (Pool u n s)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q5 := Param.instNeZeroNatLvl u
                                      have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.fits _ (fun ρ => Fintype (PoolStd u ρ.2 s)) (fun ρ => inferInstance) _ (FintObj (Pool u n s)) _ q4
                                        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :);
                                        (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                      exact Transfer.doneClose _ _ q9))), (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => DecidableEq (PoolStd u (delta% ρ.2) s)) (fun ρ => inferInstance) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (DecEqObj (Pool u n s)) (by
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                                 (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => DecidableEq (PoolStd u ρ.2 s)) (fun ρ => inferInstance) _
                                                                                 (DecEqObj (Pool u n s)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                                                               exact Transfer.doneClose _ _ q8)))⟩

def Pool.port (i : u.Index) : HP (Pool u n s) (Station u n s i) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Port ((k : Param.Index u) → Relay u (delta% ρ.2) s k) (Relay u (delta% ρ.2) s i)) (fun ρ => Port.coord (Relay u (delta% ρ.2) s) i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) (HP (Pool u n s) (Station u n s i)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q1)
         (@Transfer.tr_std q1 Type (Grid (Param.lvl u i))) :); have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStd u ρ.2 s) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pool u n s) _ (fun i =>
         PoolStd u (q2 i) s) (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s i)) _ q4 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (Param.j u n s i) _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Param.j u n s i)) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q7 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Station u n s i) _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q6 q12 :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q13 :); have q15 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port ((k : Param.Index u) → Relay u ρ.2 s k) (Relay u ρ.2 s i)) (fun ρ =>
         Port.coord (Relay u ρ.2 s) i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HP (Pool u n s) (Station u n s i)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q14 :); (Transfer.doneBase q1 _ q15 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
       exact Transfer.doneClose _ _ q18))

lemma Pool.port_orth {i j : u.Index} (h : i ≠ j) :
    hpOrth (Pool.port u n s i) (Pool.port u n s j) := by
  (suffices q0 : ∀ (x7 : ℕ), @Port.Orth (PoolStd u x7 s) (Grid (Param.lvl u i) × Fin (upDy (Nat.cast x7 * Param.jScale u s i))) (Grid (Param.lvl u j) × Fin (upDy (Nat.cast x7 * Param.jScale u s j))) (Port.coord (Relay u x7 s) i) (Port.coord
     (Relay u x7 s) j) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q7 := Pool u n s
      let q15 := Station u n s i
      let q23 := Station u n s j
      have q39 := fun (q25 : ShelfModel.Stage) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q25) (@Transfer.tr_std q25 Type
        (Grid (Param.lvl u i))) :); have q37 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q25 n q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q26 (@Transfer.Prog.models_empty q25) q27 :);
        have q29 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStd u ρ.2 s) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => PoolStd u (q26 i) s) (@Transfer.Prog.models_empty q25) q29 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Param.j u n s i)) _ (fun i_1 => Fin (upDy (Nat.cast (q26 i_1) * Param.jScale u s i))) q31 (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25) (@Transfer.Prog.rep_read q25 _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s i)) _ q28))) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q26 i_1) * Param.jScale u s i))) q30 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q34 :); have q36 := (@Transfer.Prog.fits q25 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port ((k : Param.Index u) → Relay u ρ.2 s k) (Relay u ρ.2 s i)) (fun ρ => Port.coord (Relay u ρ.2 s) i)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HP q7 q15) (fun i => ⟨PUnit.unit, q26 i⟩) q28 q35 :); (Transfer.doneBase q25 _ q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q37 :)
      have q56 := fun (q42 : ShelfModel.Stage) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Grid (Param.lvl u j))) _ (fun i => Grid (Param.lvl u j)) (@Transfer.Prog.models_empty q42) (@Transfer.tr_std q42 Type
        (Grid (Param.lvl u j))) :); have q54 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q42 n q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q43 (@Transfer.Prog.models_empty q42) q44 :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStd u ρ.2 s) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => PoolStd u (q43 i) s) (@Transfer.Prog.models_empty q42) q46 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Param.j u n s j)) _ (fun i => Fin (upDy (Nat.cast (q43 i) * Param.jScale u s j))) q48 (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42) (@Transfer.Prog.rep_read q42 _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s j)) _ q45))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q23 _ (fun i => Grid (Param.lvl u j) × Fin (upDy (Nat.cast (q43 i) * Param.jScale u s j))) q47 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q42 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port ((k : Param.Index u) → Relay u ρ.2 s k) (Relay u ρ.2 s j)) (fun ρ => Port.coord (Relay u ρ.2 s) j)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HP q7 q23) (fun i => ⟨PUnit.unit, q43 i⟩) q45 q52 :); (Transfer.doneBase q42 _ q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q54 :)
      have q64 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
        (Grid (Param.lvl u i))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (Grid (Param.lvl u j))) _ (fun i => Grid (Param.lvl u j)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type (Grid
        (Param.lvl u j))) :); have q62 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStd u ρ.2 s) _ _ q4 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => PoolStd u (q2 i) s) (@Transfer.Prog.models_empty q1) q5 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s i)) _ q4 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u n s i) _ (fun i_1 => upDy (Nat.cast
        (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin
        (Param.j u n s i)) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q15 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q8 q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s j)) _ q4 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u n s j) _ (fun i => upDy (Nat.cast (q2 i) * Param.jScale u s j)) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Param.j u n s j)) _ (fun i => Fin (upDy (Nat.cast (q2 i) * Param.jScale u s j))) q17 q20 :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q23 _ (fun i => Grid (Param.lvl u j) × Fin (upDy (Nat.cast
        (q2 i) * Param.jScale u s j))) q16 q22 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q4 :); have q41 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) (HP q7 q15) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q7) q15) q23) (port u n s i) (fun i_1 => ⟨⟨⟨PUnit.unit, PoolStd u (q2 i_1) s⟩, Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))⟩, Grid (Param.lvl u j) × Fin (upDy (Nat.cast
        (q2 i_1) * Param.jScale u s j))⟩) (fun i_1 => Port.coord (Relay u (q2 i_1) s) i) q24 q40 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q4 :); have q58 := (@Transfer.Prog.models_push q1
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP q7 q23) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP q7 q15) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q7) q15) q23) (port u n s i)) (port u n s j) (fun i_1 => ⟨⟨⟨⟨PUnit.unit, PoolStd u (q2 i_1) s⟩, Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))⟩, Grid (Param.lvl u j) × Fin
        (upDy (Nat.cast (q2 i_1) * Param.jScale u s j))⟩, Port.coord (Relay u (q2 i_1) s) i⟩) (fun i => Port.coord (Relay u (q2 i) s) j) q41 q57 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q58 :);
        have q61 := (Transfer.finish (hpOrth (port u n s i) (port u n s j)) _ q59 (fun (q60 : ShelfModel.Sample) => q0 (q2 q60)) :); (Transfer.doneBase q1 _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :)
      exact Transfer.doneClose _ _ q64); clear n port_orth; intro n)
  exact Port.coord_orth _ h

lemma station_small (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    SmallPort (Station u n s i) n := by
  exact SmallPort.prod (SmallPort.grid hn (u.lvl_dyadic i)) (u.j_sized hn hs i).small

private def subCount (s' : Finset u.Index) : ℕˢ :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => ∏ i ∈ s', Nat.card (Relay u (delta% ρ.2) s i)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ s', Nat.card (Relay u ρ.2 s i)) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
       exact Transfer.doneClose _ _ q8))

lemma pool_small (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : SmallPort (Pool u n s) n := by
  have H (t : Finset u.Index) : PowTwo (subCount u n s t) ∧
      ∃ k : ℕ, subCount u n s t ≤ n ^ k := by
    induction t using Finset.induction with
    | empty =>
      rw [show subCount u n s ∅ = 1 by (suffices q0 : ∀ (x6 : ℕ), @Eq ℕ (∏ i ∈ ∅, Nat.card (Relay u x6 s i)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5
                                             (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ ∅, Nat.card (Relay u ρ.2 s i)) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :);
                                             (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
                                           have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.tr_eq _ _ (subCount u n s ∅) _ _ _ q13
                                             (@Transfer.tr_std q1 ℕ 1) :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                           exact Transfer.doneClose _ _ q19); clear n pool_small hn; intro n); simp]
      exact ⟨⟨0,by (suffices q0 : @Eq ℕ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                       have q2 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Nat.cast 2)
                       have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q1 q2
                       have q4 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q3 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                       have q5 := Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 0) _ q4
                       have q6 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first ℕ 1) q5
                       exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); simp⟩, 0, (pow_zero _).ge⟩
    | @insert i t hi ih =>
      rw [show subCount u n s (insert i t) =
          hcard (Station u n s i) * subCount u n s t by
        (suffices q0 : ∀ (n : ℕ), ∏ i ∈ insert i t, Nat.card (Relay u n s i) = Nat.card (Grid (Param.lvl u i) × Fin (upDy (Nat.cast n * Param.jScale u s i))) * ∏ i ∈ t, Nat.card (Relay u n s i) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q4) q6 :);
              have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ insert i t, Nat.card (Relay u ρ.2 s i)) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
            let q14 := Station u n s i
            have q15 := @instMulHy._proof_1 ℕ instMulNat (hcard q14) (subCount u n s t)
            have q32 := fun (q25 : ShelfModel.Stage) => have q30 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q25 n q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q26
              (@Transfer.Prog.models_empty q25) q27 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ t, Nat.card (Relay u ρ.2 s i)) _ (fixed ℕ) _ q28 (@Transfer.tr_std q25 Type ℕ) :); (Transfer.doneBase q25 _ q29 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q30 :)
            have q40 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q1)
              (@Transfer.tr_std q1 Type (Grid (Param.lvl u i))) :); have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s i)) _ q12 :);
              have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u n s i) _ (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q17 :);
              have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Param.j u n s i)) _ (fun i_1 => Fin (upDy (Nat.cast
              (q2 i_1) * Param.jScale u s i))) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i_1 =>
              Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q14) _ q22 :);
              have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q14) _ (fun i_1 => Nat.card (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i)))) (@Transfer.Prog.models_empty q1) q23 :);
              have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q12 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (subCount u n s t) _ (fun i => ∏ i_1 ∈ t, Nat.card (Relay u
              (q2 i) s i_1)) q24 q33 :); have q35 := (Transfer.tr_eq _ _ (subCount u n s (insert i t)) _ _ _ q13 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q34) :); have q37 := (Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0
              (q2 q36)) :); (Transfer.doneBase q1 _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
            exact Transfer.doneClose _ _ q40); clear n pool_small hn ih; intro n); exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩ := station_small u n s hn hs i
      obtain ⟨b,l,hl⟩ := ih
      refine ⟨a.mul b, k + l, ?_⟩
      (suffices q0 : ∀ (n : ℕ), Nat.card (Grid (Param.lvl u i) × Fin (upDy (Nat.cast n * Param.jScale u s i))) ≤ n ^ k → ∏ i ∈ t, Nat.card (Relay u n s i) ≤ n ^ l → Nat.card (Grid (Param.lvl u i) × Fin (upDy
         (Nat.cast n * Param.jScale u s i))) * ∏ i ∈ t, Nat.card (Relay u n s i) ≤ n ^ (k + l) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := Station u n s i
          let q14 := hcard q4
          have q28 := fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 n q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q22
            (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ t, Nat.card (Relay u ρ.2 s i)) _ (fixed ℕ) _ q24 (@Transfer.tr_std q21 Type ℕ) :); (Transfer.doneBase q21 _ q25 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q26 :)
          let q31 := subCount u n s t
          have q52 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (k + l) n
          have q62 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q1)
            (@Transfer.tr_std q1 Type (Grid (Param.lvl u i))) :); have q60 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s i)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u n s i) _
            (fun i_1 => upDy (Nat.cast (q2 i_1) * Param.jScale u s i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ (HFin (Param.j u n s i)) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) q5 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :);
            have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * Param.jScale u s i))) (@Transfer.Prog.models_empty q1) q11 :);
            have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => Nat.card (Grid (Param.lvl u i) × Fin (upDy (Nat.cast
            (q2 i_1) * Param.jScale u s i)))) (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow k n) _ q6 :); have q17 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ (n ^ k :) _ (fun i => q2 i ^ k :) q15 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q59 := (fun (q19 : Reidx q1) (q20 : (∀ (i_1 : ShelfModel.Sample), Nat.card
            (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q19.run i_1)) * Param.jScale u s i))) ≤ q2 (q19.run i_1) ^ k :)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q19.run i))
            (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q3 q19) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _
            (fun i => ∏ i_1 ∈ t, Nat.card (Relay u (q2 (q19.run i)) s i_1)) (@Transfer.Prog.models_empty q19.stage) q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow l n) _ q29 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ l :) _ (fun i => q2 (q19.run i) ^ l :) q32 q33 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q58 := (fun
            (q36 : Reidx q19.stage) (q37 : (∀ (i : ShelfModel.Sample), ∏ i_1 ∈ t, Nat.card (Relay u (q2 (q19.run (q36.run i))) s i_1) ≤ q2 (q19.run (q36.run i)) ^ l :)) => have q38 := (@Transfer.tr_std q36.stage Type (Grid
            (Param.lvl u i)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid (Param.lvl u i))) _ (fun i_1 => Grid (Param.lvl u i)) (@Transfer.Prog.models_empty q36.stage) q38 :);
            have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Param.j u n s i) _ (fun i_1 => upDy (Nat.cast (q2 (q19.run (q36.run i_1))) * Param.jScale u s i)) (@Transfer.Prog.models_empty q36.stage)
            (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 n (Param.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q19) q36))) :);
            have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Param.j u n s i)) _ (fun i_1 => Fin (upDy (Nat.cast (q2
            (q19.run (q36.run i_1))) * Param.jScale u s i))) q39 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _
            (fun i_1 => Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q19.run (q36.run i_1))) * Param.jScale u s i))) (@Transfer.Prog.models_empty q36.stage) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
            (hcard._proof_1 q4) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => Nat.card (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q19.run (q36.run i_1))) * Param.jScale u s i))))
            (@Transfer.Prog.models_empty q36.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q19.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx
            (Rep.reidx q3 q19) q36) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => ∏ i_1 ∈ t, Nat.card (Relay u (q2
            (q19.run (q36.run i))) s i_1)) q46 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q14 q31) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q14 * q31) _
            (fun i_1 => Nat.card (Grid (Param.lvl u i) × Fin (upDy (Nat.cast (q2 (q19.run (q36.run i_1))) * Param.jScale u s i))) * ∏ i ∈ t, Nat.card (Relay u (q2 (q19.run (q36.run i_1))) s i))
            (@Transfer.Prog.models_empty q36.stage) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ (k + l) :) _ (fun i => q2 (q19.run (q36.run i)) ^ (k + l) :) q51
            (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q47) :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q56 := (fun (q55 : ShelfModel.Sample) => q0 _ (q20 (q36.run q55)) (q37 q55) :);
            (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q54 q56) :) :); (Transfer.dischargeProof _ _ _ hl _ q35 q58 :) :); (Transfer.dischargeProof _ _ _ hk _ q18 q59 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q60 :)
          exact Transfer.doneClose _ _ q62); clear n pool_small hn a hk b hl; intro n hk hl)
      rw [pow_add]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show subCount u n s Finset.univ = hcard (Pool u n s) by
    (suffices q0 : ∀ (n : ℕ), ∏ i, Nat.card (Relay u n s i) = Nat.card (PoolStd u n s) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q4) q6 :);
          have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i, Nat.card (Relay u ρ.2 s i)) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
        have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStd u ρ.2 s) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Pool u n s) _ (fun i => PoolStd u (q2 i) s) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Pool u n s)) _ q15 :);
          have q17 := (Transfer.tr_eq _ _ (subCount u n s Finset.univ) (hcard (Pool u n s)) _ _ q13 q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
        exact Transfer.doneClose _ _ q22); clear n pool_small hn H; intro n); exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩

instance : Nonempty (Pool u n s) := by
  (suffices q0 : ∀ (n : ℕ), Nonempty (PoolStd u n s) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStd u ρ.2 s) _ _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_nonempty (Pool u n s) _ q5) (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :);
        (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
      exact Transfer.doneClose _ _ q10); clear n instNonemptyElPool; intro n)
  have hj (i : u.Index) : NeZero (jStd u n s i) :=
    ⟨by
      obtain ⟨⟨k,hk⟩,_⟩ := (upDySpec (n * u.jScale s i)).2
      change jStd u n s i = _ at hk
      rw [hk]
      positivity⟩
  infer_instance

end

variable {E : Geo} {u : Param}

structure Workshop (D : ActData E u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (Pool u D.n s ×ᵢ Probe u D.n s)

namespace Workshop

variable {D : ActData E u} {s : ℝ} (W : Workshop D s)

def pool := hpSub W.port hpFst
def probe := hpSub W.port hpSnd
def station (i : u.Index) := hpSub W.pool (Pool.port u D.n s i)
def fl := hpSub (W.station none) hpSnd

lemma orth : hpOrth W.pool W.probe := hpFst_orth_snd.inside W.port
lemma orth_probe (i : u.Index) : hpOrth (W.station i) W.probe := W.orth.sub_left _
lemma orth_station {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  (Pool.port_orth u D.n s h).inside W.pool
lemma orth_fl : hpOrth W.fl W.probe := (W.orth_probe _).sub_left _

def both (i : u.Index) := hpPair (W.station i) W.probe (W.orth_probe i)

lemma orth_both {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  (W.orth_station h).pair (W.orth_probe i) _

lemma orth_fl_both (i : Fin u.cap) : hpOrth W.fl (W.both (some i)) :=
  (W.orth_both (by simp)).sub_left hpSnd

def gauge : Gauge D.script where
  theta := D.arena.theta
  unit := D.arena.theta_unit
  arch := D.arena.theta_arch
  J := u.k D.n s
  port := W.probe
  fits := (u.k_sized D.large W.pos).bdd

lemma nonempty (D : ActData E u) (hs : 0 < s) : Nonempty (Workshop D s) :=
  (D.room.port ((pool_small _ _ _ D.large hs).prod (u.k_sized D.large hs).small)).map
    fun p ↦ ⟨hs,p⟩

variable (J : ArchKit D.arena) {M : Type} (l : Layout u M)

def testF (β : M → ℤ) (t : u.Γ) : D.script.R :=
  Op.inflate (W.station none) (J.torTest (u.lvl none) _ t
    (gates D.arena l (u.lvl_dvd _) β))

def testO (i : Fin u.cap) (β : M → ℤ) : D.script.R :=
  Op.inflate (W.both (some i)) (J.formalTest (u.lvl (some i)) _ _
    (gates D.arena l (u.lvl_dvd _) β))

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
