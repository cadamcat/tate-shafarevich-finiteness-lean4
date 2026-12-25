-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.SF.ActData

public import OAI.NumberTheory.ShaAV.SF.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic

/- Modified from ShaFiniteness.Jets.Pool; see also credits in ShaFiniteness. -/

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
variable (u : ParamV)

def jStdV (n : ℕ) (s : ℝ) (i : u.Index) := upDy (n * u.jScale s i)

def kStdV (n : ℕ) (s : ℝ) := upDy (n * (s * u.L ^ 2))

abbrev RelayV (n : ℕ) (s : ℝ) (i : u.Index) :=
  CoordV u (u.lvl i) (jStdV u n s i)

abbrev PoolStdV (n : ℕ) (s : ℝ) := ∀ i : u.Index, RelayV u n s i

variable (n : ℕˢ) (s : ℝ)

abbrev StationV (i : u.Index) := HCoordV u (u.lvl i) (u.j n s i)

abbrev ProbeV := HFin (u.k n s)

def PoolV : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => PoolStdV u (delta% ρ.2) s) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)

open Classical in
instance : HIdx (PoolV u n s) := ⟨(@Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fintype (PoolStdV u (delta% ρ.2) s)) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @inferInstance (Fintype (PoolStdV u (delta% ρ.2) s)) (@Pi.instFintype
  (ParamV.Index u) (RelayV u (delta% ρ.2) s) _ _ (fun (a : ParamV.Index u) => @instFintypeProd (ParamV.Grid u (ParamV.lvl u a)) (PadV u.dim (jStdV u (delta% ρ.2) s a)) (@GridV.instFintype u.dim (ParamV.lvl u a) (((fun hpb0 => (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       exact ParamV.instNeZeroNatLvl u hpb0))) : ∀ (a : ParamV.Index u), NeZero (ParamV.lvl u a)) a)) _))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (FintObj (PoolV u n s)) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q5 := ParamV.instNeZeroNatLvl u
                                       have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.fits _ (fun ρ => Fintype (PoolStdV u ρ.2 s)) (fun ρ => inferInstance) _ (FintObj (PoolV u n s)) _ q4
                                         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :);
                                         (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                       exact Transfer.doneClose _ _ q9))), (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => DecidableEq (PoolStdV u (delta% ρ.2) s)) (fun ρ => inferInstance) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (DecEqObj (PoolV u n s)) (by
                                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                  ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => DecidableEq (PoolStdV u ρ.2 s)) (fun ρ =>
                                                                                  inferInstance) _ (DecEqObj (PoolV u n s)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                  (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :); (Transfer.doneBase q1 _ q5 :) :);
                                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                                                                exact Transfer.doneClose _ _ q8)))⟩

def PoolV.port (i : u.Index) : HP (PoolV u n s) (StationV u n s i) :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Port ((k : ParamV.Index u) → RelayV u (delta% ρ.2) s k) (RelayV u (delta% ρ.2) s i)) (fun ρ => Port.coord (RelayV u (delta% ρ.2) s) i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) (HP (PoolV u n s) (StationV u n s i)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q9 := ParamV.j u n s i
       have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
       let q13 := q9 ^ (u.dim + 1)
       have q26 := fun (q1 : ShelfModel.Stage) => have q7 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u
         (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q7 :); have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStdV u ρ.2 s) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (PoolV u n s) _ (fun i => PoolStdV u (q2 i) s) (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s i)) _ q4 :); have q12 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q15 :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q9) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q16 (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :);
         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPadV u.dim q9) _ (fun i_1 => Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q8 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (StationV u n s i) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
         (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q6 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q21 :); have q23 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port
         ((k : ParamV.Index u) → RelayV u ρ.2 s k) (RelayV u ρ.2 s i)) (fun ρ => Port.coord (RelayV u ρ.2 s) i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HP (PoolV u n s) (StationV u n s i)) (fun i =>
         ⟨PUnit.unit, q2 i⟩) q4 q22 :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
       exact Transfer.doneClose _ _ q26))

lemma PoolV.port_orth {i j : u.Index} (h : i ≠ j) :
    hpOrth (PoolV.port u n s i) (PoolV.port u n s j) := by
  (suffices q0 : ∀ (x7 : ℕ), @Port.Orth (PoolStdV u x7 s) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast x7 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast x7 * ParamV.jScale u s i))) (ParamV.Grid u (ParamV.lvl u j) × Fin
     (upDy (Nat.cast x7 * ParamV.jScale u s j) ^ (u.dim + 1)) × Fin (upDy (Nat.cast x7 * ParamV.jScale u s j))) (Port.coord (RelayV u x7 s) i) (Port.coord (RelayV u x7 s) j) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      let q7 := PoolV u n s
      let q11 := u.dim + 1
      let q12 := ParamV.j u n s i
      have q13 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q11 q12
      let q16 := q12 ^ q11
      let q19 := HFin q16
      let q25 := StationV u n s i
      let q29 := ParamV.j u n s j
      have q30 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q11 q29
      let q33 := q29 ^ q11
      let q36 := HFin q33
      let q42 := StationV u n s j
      let q63 := HP q7 q25
      have q67 := fun (q44 : ShelfModel.Stage) => have q50 := (@Transfer.tr_std q44 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
        (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q44) q50 :); have q65 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q44 n q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q45
        (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStdV u ρ.2 s) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => PoolStdV u (q45 i) s)
        (@Transfer.Prog.models_empty q44) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i_1 => upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i) ^ q11) (@Transfer.Prog.models_empty q44)
        (@Transfer.Prog.rep_read q44 _ _ _ _ _ q13 _ (@Transfer.Prog.models_push q44 (PUnit.{1}) _ _ _ q12 _ _ (@Transfer.Prog.models_empty q44) (@Transfer.Prog.rep_read q44 _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s i)) _ q47))) :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i) ^ q11))
        (@Transfer.Prog.models_empty q44) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q44)
        (@Transfer.Prog.rep_read q44 _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s i)) _ q47) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HFin q12) _ (fun i_1 => Fin (upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i))) q54 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HPadV u.dim q12) _ (fun i_1 => Fin (upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i) ^ q11) × Fin (upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i))) q51 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q45 i_1) * ParamV.jScale u s i) ^ q11) × Fin (upDy (Nat.cast
        (q45 i_1) * ParamV.jScale u s i))) q49 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q61 :); have q64 := (@Transfer.Prog.fits q44 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port
        ((k : ParamV.Index u) → RelayV u ρ.2 s k) (RelayV u ρ.2 s i)) (fun ρ => Port.coord (RelayV u ρ.2 s) i) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q63 (fun i => ⟨PUnit.unit, q45 i⟩) q47 q62 :);
        (Transfer.doneBase q44 _ q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type ℕ) q65 :)
      let q69 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q25) q42
      have q93 := fun (q71 : ShelfModel.Stage) => have q77 := (@Transfer.tr_std q71 Type (ParamV.Grid u (ParamV.lvl u j)) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u (ParamV.lvl u j))) _ (fun i =>
        ParamV.Grid u (ParamV.lvl u j)) (@Transfer.Prog.models_empty q71) q77 :); have q91 := (fun (q72 : ShelfModel.Sample → ℕ) (q73 : Rep q71 n q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q72
        (@Transfer.Prog.models_empty q71) q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStdV u ρ.2 s) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => PoolStdV u (q72 i) s)
        (@Transfer.Prog.models_empty q71) q75 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q33 _ (fun i => upDy (Nat.cast (q72 i) * ParamV.jScale u s j) ^ q11) (@Transfer.Prog.models_empty q71)
        (@Transfer.Prog.rep_read q71 _ _ _ _ _ q30 _ (@Transfer.Prog.models_push q71 (PUnit.{1}) _ _ _ q29 _ _ (@Transfer.Prog.models_empty q71) (@Transfer.Prog.rep_read q71 _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s j)) _ q74))) :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q36 _ (fun i => Fin (upDy (Nat.cast (q72 i) * ParamV.jScale u s j) ^ q11))
        (@Transfer.Prog.models_empty q71) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => upDy (Nat.cast (q72 i) * ParamV.jScale u s j)) (@Transfer.Prog.models_empty q71)
        (@Transfer.Prog.rep_read q71 _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s j)) _ q74) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HFin q29) _ (fun i => Fin (upDy (Nat.cast (q72 i) * ParamV.jScale u s j))) q81 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HPadV u.dim q29) _ (fun i => Fin (upDy (Nat.cast (q72 i) * ParamV.jScale u s j) ^ q11) × Fin (upDy (Nat.cast (q72 i) * ParamV.jScale u s j))) q78 q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => ParamV.Grid u (ParamV.lvl u j) × Fin (upDy (Nat.cast (q72 i) * ParamV.jScale u s j) ^ q11) × Fin (upDy (Nat.cast
        (q72 i) * ParamV.jScale u s j))) q76 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q88 :); have q90 := (@Transfer.Prog.fits q71 ((_ : PUnit.{1}) × ℕ) (fun ρ => Port
        ((k : ParamV.Index u) → RelayV u ρ.2 s k) (RelayV u ρ.2 s j)) (fun ρ => Port.coord (RelayV u ρ.2 s) j) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HP q7 q42) (fun i =>
        ⟨PUnit.unit, q72 i⟩) q74 q89 :); (Transfer.doneBase q71 _ q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℕ) q91 :)
      have q101 := fun (q1 : ShelfModel.Stage) => have q9 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 =>
        ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q9 :); have q27 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u j)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u
        (ParamV.lvl u j))) _ (fun i => ParamV.Grid u (ParamV.lvl u j)) (@Transfer.Prog.models_empty q1) q27 :); have q99 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStdV u ρ.2 s) _ _ q4 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => PoolStdV u
        (q2 i) s) (@Transfer.Prog.models_empty q1) q5 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s i)) _ q4 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 =>
        upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ q11)
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q15) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _
        (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ q11)) (@Transfer.Prog.models_empty q1) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin q12) _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) q20 (@Transfer.Prog.rep_readType q1 _ _ _ _ q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HPadV u.dim q12) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ q11) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q10 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ q11) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) q8 q24 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s j)) _ q4 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => upDy
        (Nat.cast (q2 i) * ParamV.jScale u s j)) (@Transfer.Prog.models_empty q1) q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q33 _ (fun i => upDy (Nat.cast (q2 i) * ParamV.jScale u s j) ^ q11)
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q32) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q36 _ (fun i =>
        Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s j) ^ q11)) (@Transfer.Prog.models_empty q1) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin q29) _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * ParamV.jScale u s j))) q37 (@Transfer.Prog.rep_readType q1 _ _ _ _ q32) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
        (HPadV u.dim q29) _ (fun i => Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s j) ^ q11) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s j))) q28 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q42 _ (fun i => ParamV.Grid u (ParamV.lvl u j) × Fin (upDy (Nat.cast (q2 i) * ParamV.jScale u s j) ^ q11) × Fin (upDy (Nat.cast
        (q2 i) * ParamV.jScale u s j))) q26 q41 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q4 :); have q70 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) q63 q69 (port u n s i) (fun i_1 => ⟨⟨⟨PUnit.unit, PoolStdV u (q2 i_1) s⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ q11) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))⟩, ParamV.Grid u (ParamV.lvl u j) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s j) ^ q11) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s j))⟩) (fun i_1 => Port.coord (RelayV u
        (q2 i_1) s) i) q43 q68 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q4 :); have q95 := (@Transfer.Prog.models_push q1 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2)
        (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP q7 q42) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) q63 q69 (port u n s i)) (port u n s j) (fun i_1 => ⟨⟨⟨⟨PUnit.unit, PoolStdV u
        (q2 i_1) s⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ q11) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))⟩, ParamV.Grid u (ParamV.lvl u j) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s j) ^ q11) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s j))⟩, Port.coord (RelayV u (q2 i_1) s) i⟩) (fun i => Port.coord (RelayV u (q2 i) s) j) q70 q94 :); have q96 := (Transfer.Prog.tr_readProp _
        (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q95 :); have q98 := (Transfer.finish (hpOrth (port u n s i) (port u n s j)) _ q96 (fun (q97 : ShelfModel.Sample) => q0 (q2 q97)) :); (Transfer.doneBase q1 _ q98 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q99 :)
      exact Transfer.doneClose _ _ q101); clear n port_orth; intro n)
  exact Port.coord_orth _ h

lemma station_smallV (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) (i : u.Index) :
    SmallPort (StationV u n s i) n := by
  exact SmallPort.prod (SmallPort.gridV u hn (u.lvl_dyadic i)) ((u.j_sized hn hs i).smallPadV _)

private def subCountV (s' : Finset u.Index) : ℕˢ :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fun ρ => ∏ i ∈ s', Nat.card (RelayV u (delta% ρ.2) s i)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ s', Nat.card (RelayV u ρ.2 s i)) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
       exact Transfer.doneClose _ _ q8))

lemma pool_smallV (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) : SmallPort (PoolV u n s) n := by
  have H (t : Finset u.Index) : PowTwo (subCountV u n s t) ∧
      ∃ k : ℕ, subCountV u n s t ≤ n ^ k := by
    induction t using Finset.induction with
    | empty =>
      rw [show subCountV u n s ∅ = 1 by (suffices q0 : ∀ (x6 : ℕ), @Eq ℕ (∏ i ∈ ∅, Nat.card (RelayV u x6 s i)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5
                                              (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ ∅, Nat.card (RelayV u ρ.2 s i)) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :);
                                              (Transfer.doneBase q4 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
                                            have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                              (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.tr_eq _ _ (subCountV u n s ∅) _ _ _ q13
                                              (@Transfer.tr_std q1 ℕ 1) :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                            exact Transfer.doneClose _ _ q19); clear n pool_smallV hn; intro n); simp]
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
      rw [show subCountV u n s (insert i t) =
          hcard (StationV u n s i) * subCountV u n s t by
        (suffices q0 : ∀ (n : ℕ), ∏ i ∈ insert i t, Nat.card (RelayV u n s i) = Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast n * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
           (Nat.cast n * ParamV.jScale u s i))) * ∏ i ∈ t, Nat.card (RelayV u n s i) from (by
            set_option backward.isDefEq.respectTransparency false in
            have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q4) q6 :);
              have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ insert i t, Nat.card (RelayV u ρ.2 s i)) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
            let q14 := StationV u n s i
            have q15 := @instMulHy._proof_1 ℕ instMulNat (hcard q14) (subCountV u n s t)
            let q18 := ParamV.j u n s i
            have q19 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q18
            let q22 := q18 ^ (u.dim + 1)
            have q40 := fun (q33 : ShelfModel.Stage) => have q38 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q33 n q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q34
              (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ t, Nat.card (RelayV u ρ.2 s i)) _ (fixed ℕ) _ q36 (@Transfer.tr_std q33 Type ℕ) :); (Transfer.doneBase q33 _ q37 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type ℕ) q38 :)
            have q48 := fun (q1 : ShelfModel.Stage) => have q16 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u
              (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q16 :); have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
              ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n
              (ParamV.jScale u s i)) _ q12 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q20 :);
              have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q1)
              (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q21) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q22) _
              (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q18) _
              (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q25 (@Transfer.Prog.rep_readType q1 _ _ _ _ q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :);
              have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPadV u.dim q18) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
              (q2 i_1) * ParamV.jScale u s i))) q17 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i_1 =>
              ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty q1) q29 :);
              have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q14) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q14) _ (fun i_1 => Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
              (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)))) (@Transfer.Prog.models_empty q1) q31 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
              (Transfer.doneClose _ _ q40) _ q12 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (subCountV u n s t) _ (fun i => ∏ i_1 ∈ t, Nat.card (RelayV u (q2 i) s i_1)) q32 q41 :); have q43 := (Transfer.tr_eq _ _
              (subCountV u n s (insert i t)) _ _ _ q13 (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q42) :); have q45 := (Transfer.finish _ _ q43 (fun (q44 : ShelfModel.Sample) => q0 (q2 q44)) :); (Transfer.doneBase q1 _ q45 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
            exact Transfer.doneClose _ _ q48); clear n pool_smallV hn ih; intro n); exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩ := station_smallV u n s hn hs i
      obtain ⟨b,l,hl⟩ := ih
      refine ⟨a.mul b, k + l, ?_⟩
      (suffices q0 : ∀ (n : ℕ), Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast n * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast n * ParamV.jScale u s i))) ≤ n ^ k → ∏ i ∈ t, Nat.card
         (RelayV u n s i) ≤ n ^ l → Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast n * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast n * ParamV.jScale u s i))) * ∏ i ∈ t, Nat.card
         (RelayV u n s i) ≤ n ^ (k + l) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := StationV u n s i
          let q6 := GermKit.U.standard Type
          let q8 := ParamV.j u n s i
          have q9 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q8
          let q13 := q8 ^ (u.dim + 1)
          let q16 := HFin q13
          let q24 := hcard q4
          have q38 := fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 n q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q32
            (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i ∈ t, Nat.card (RelayV u ρ.2 s i)) _ (fixed ℕ) _ q34 (@Transfer.tr_std q31 Type ℕ) :); (Transfer.doneBase q31 _ q35 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q36 :)
          let q41 := subCountV u n s t
          have q66 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (k + l) n
          have q76 := fun (q1 : ShelfModel.Stage) => have q5 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
            (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q5 :); have q74 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s i)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i_1 => upDy
            (Nat.cast (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast
            (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
            have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q1) q15 :);
            have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin q8) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q17 (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :);
            have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPadV u.dim q8) _ (fun i_1 => Fin (upDy (Nat.cast
            (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q7 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
            (q2 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _
            (fun i_1 => Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)))) (@Transfer.Prog.models_empty q1) q23 :);
            have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow k n) _ q10 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ k) _ (fun i => q2 i ^ k) q25 q26 :);
            have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q73 := (fun (q29 : Reidx q1) (q30 : ∀ (i_1 : ShelfModel.Sample), Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2
            (q29.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run i_1)) * ParamV.jScale u s i))) ≤ q2 (q29.run i_1) ^ k) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
            (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q3 q29) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q41 _ (fun i => ∏ i_1 ∈ t, Nat.card (RelayV u (q2 (q29.run i)) s i_1)) (@Transfer.Prog.models_empty q29.stage) q40 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow l n) _ q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ l) _ (fun i => q2 (q29.run i) ^ l) q42 q43 :); have q45 := (Transfer.Prog.tr_readProp _
            (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q72 := (fun (q46 : Reidx q29.stage) (q47 : ∀ (i : ShelfModel.Sample), ∏ i_1 ∈ t, Nat.card (RelayV u (q2 (q29.run (q46.run i))) s i_1) ≤ q2 (q29.run (q46.run i)) ^ l) =>
            have q48 := (@Transfer.tr_std q46.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u
            (ParamV.lvl u i)) (@Transfer.Prog.models_empty q46.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i))
            (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 n (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q46.stage)
            (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q29) q46))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1))
            (@Transfer.Prog.models_empty q46.stage) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q50) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q16 _
            (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q46.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin q8) _
            (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i))) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :);
            have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPadV u.dim q8) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run
            (q46.run i_1))) * ParamV.jScale u s i))) q49 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q4 _ (fun i_1 => ParamV.Grid u
            (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i)))
            (@Transfer.Prog.models_empty q46.stage) q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i_1 => Nat.card
            (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i))))
            (@Transfer.Prog.models_empty q46.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q29.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
            (Rep.reidx q3 q29) q46) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => ∏ i_1 ∈ t, Nat.card (RelayV u (q2
            (q29.run (q46.run i))) s i_1)) q60 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q24 q41) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q24 * q41) _
            (fun i_1 => Nat.card (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q29.run (q46.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q29.run
            (q46.run i_1))) * ParamV.jScale u s i))) * ∏ i ∈ t, Nat.card (RelayV u (q2 (q29.run (q46.run i_1))) s i)) (@Transfer.Prog.models_empty q46.stage) q64 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (n ^ (k + l)) _ (fun i => q2 (q29.run (q46.run i)) ^ (k + l)) q65 (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q61) :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :); have q70 := (fun
            (q69 : ShelfModel.Sample) => q0 _ (q30 (q46.run q69)) (q47 q69) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q68 q70) :) :); (Transfer.dischargeProof _ _ _ hl _ q45 q72 :) :);
            (Transfer.dischargeProof _ _ _ hk _ q28 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q74 :)
          exact Transfer.doneClose _ _ q76); clear n pool_smallV hn a hk b hl; intro n hk hl)
      rw [pow_add _ k l]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show subCountV u n s Finset.univ = hcard (PoolV u n s) by
    (suffices q0 : ∀ (n : ℕ), ∏ i, Nat.card (RelayV u n s i) = Nat.card (PoolStdV u n s) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q4 n q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q5 (@Transfer.Prog.models_empty q4) q6 :);
          have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ∏ i, Nat.card (RelayV u ρ.2 s i)) _ (fixed ℕ) _ q7 (@Transfer.tr_std q4 Type ℕ) :); (Transfer.doneBase q4 _ q8 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℕ) q9 :)
        have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStdV u ρ.2 s) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (PoolV u n s) _ (fun i => PoolStdV u (q2 i) s) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (PoolV u n s)) _ q15 :);
          have q17 := (Transfer.tr_eq _ _ (subCountV u n s Finset.univ) (hcard (PoolV u n s)) _ _ q13 q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
        exact Transfer.doneClose _ _ q22); clear n pool_smallV hn H; intro n); exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩

instance : Nonempty (PoolV u n s) := by
  (suffices q0 : ∀ (n : ℕ), Nonempty (PoolStdV u n s) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => PoolStdV u ρ.2 s) _ _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_nonempty (PoolV u n s) _ q5) (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :);
        (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
      exact Transfer.doneClose _ _ q10); clear n instNonemptyElPoolV; intro n)
  have hj (i : u.Index) : NeZero (jStdV u n s i) :=
    ⟨by
      obtain ⟨⟨k,hk⟩,_⟩ := (upDySpec (n * u.jScale s i)).2
      change jStdV u n s i = _ at hk
      rw [hk]
      positivity⟩
  infer_instance

end

variable {u : ParamV}

structure WorkshopV (D : ActDataV u) (s : ℝ) where
  pos : 0 < s
  port : HP D.S (PoolV u D.n s ×ᵢ ProbeV u D.n s)

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def pool := hpSub W.port hpFst
def probe := hpSub W.port hpSnd
def station (i : u.Index) := hpSub W.pool (PoolV.port u D.n s i)
def fl := hpSub (W.station none) (hpSub hpSnd hpSnd)

lemma orth : hpOrth W.pool W.probe := hpFst_orth_snd.inside W.port
lemma orth_probe (i : u.Index) : hpOrth (W.station i) W.probe := W.orth.sub_left _
lemma orth_station {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.station j) :=
  (PoolV.port_orth u D.n s h).inside W.pool
lemma orth_fl : hpOrth W.fl W.probe := (W.orth_probe _).sub_left _

def both (i : u.Index) := hpPair (W.station i) W.probe (W.orth_probe i)

lemma orth_both {i j : u.Index} (h : i ≠ j) : hpOrth (W.station i) (W.both j) :=
  (W.orth_station h).pair (W.orth_probe i) _

lemma orth_fl_both (i : Fin u.cap) : hpOrth W.fl (W.both (some i)) :=
  (W.orth_both (by simp)).sub_left (hpSub hpSnd hpSnd)

def gauge : Gauge D.script where
  theta := D.arena.theta
  unit := D.arena.theta_unit
  arch := D.arena.theta_arch
  J := u.k D.n s
  port := W.probe
  fits := (u.k_sized D.large W.pos).bdd

lemma nonempty (D : ActDataV u) (hs : 0 < s) : Nonempty (WorkshopV D s) :=
  (D.room.port ((pool_smallV _ _ _ D.large hs).prod (u.k_sized D.large hs).small)).map
    fun p ↦ ⟨hs,p⟩

variable (J : ArchKitV D.arena) {M : Type} (l : LayoutV u M)

def testF (β : M → ℤ) (t : u.Γ) : D.script.R :=
  Op.inflate (W.station none) (J.torTest (u.lvl none) _ t
    (gatesV D.arena l (u.lvl_dvd _) β))

def testO (i : Fin u.cap) (β : M → ℤ) (e : Fin u.dim) : D.script.R :=
  Op.inflate (W.both (some i)) (J.formalTest (u.lvl (some i)) _ _ e
    (gatesV D.arena l (u.lvl_dvd _) β))

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
