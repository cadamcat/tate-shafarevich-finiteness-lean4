-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Invite
public import OAI.NumberTheory.ShaFiniteness.Initial.Hall
public import OAI.NumberTheory.EllipticRank.Ambient.Budget

/-!
# Choices giving a soundstage

Shared interface for the operator and initial-model implementations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits Square NSA ScaleSeq OAI.NumberTheory.EllipticRank.Casting

set_option synthInstance.maxSize 4096

abbrev field (d : Script) : StationField := { K := d.K }
abbrev nf (d : Script) : NF := std (field d)
abbrev lanes (d : Script) (h : Hall) := h.I ×ᵢ d.S
abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

instance (d : Script) (h : Hall) : Nonempty (lanes d h) := ⟨ipair (Classical.choice h.ne) (Classical.choice d.ne)⟩

abbrev data (κ : ℝ) (d : Script) (h : Hall)
    (kit : (nf d).kits) (primes : HFinset hPrimes) : StageData where
  k := nf d
  kit := kit
  K0 := std κ
  n := d.n
  bar := StageSize.R.v
  L := lanes d h
  primes := primes
  q := std two

structure Setup where
  κ : ℝ
  d : Script
  h : Hall
  invites : Invites d
  big : 10^12 ≤ κ
  kit : (nf d).kits
  primes : HFinset hPrimes
  limits : StageLimits (data κ d h kit primes)
  has (p : Nat.Primes) : std p ∈ primes

abbrev Setup.stage (u : Setup) : Soundstage := ⟨_, u.limits⟩
abbrev Setup.params (u : Setup) : Params := u.stage.finish


/-- Include an embedding. With result Obj provided, ★ unfolds our NF. -/
def fin (d : Script) (p : Nat.Primes) (v : FinEmb d.K p) : (nf d).fin (std p) :=
  Transfer.Prog.read PUnit.{1} (fun ρ => FinEmb d.K p) (fun ρ => v) Transfer.Prog.empty (NF.fin (nf d) (std p)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
       have q2 := @Transfer.tr_std ShelfModel.Stage.first StationField (field d)
       have q3 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf d) _ (fun i => field d) q1 q2
       have q4 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
       have q5 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q3 q4
       have q6 := Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q5
       exact Transfer.Prog.fits _ (fun ρ => FinEmb d.K p) (fun ρ => v) _ (NF.fin (nf d) (std p)) _ q1 q6))

example (d : Script) (p : Nat.Primes) (v w : FinEmb d.K p) (h : v ≠ w) :
    fin d p v ≠ fin d p w := by
  unfold fin
  (suffices q0 : @Not (@Eq (@FinEmb ((field d).K) ((field d).field) p) v w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := @Transfer.tr_std ShelfModel.Stage.first StationField (field d)
      have q3 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf d) _ (fun i => field d) q1 q2
      have q4 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
      have q5 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q3 q4
      have q6 := Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q5
      have q7 := Transfer.Prog.fits _ (fun ρ => FinEmb d.K p) (fun ρ => v) _ (NF.fin (nf d) (std p)) _ q1 q6
      have q8 := Transfer.Prog.fits _ (fun ρ => FinEmb d.K p) (fun ρ => w) _ (NF.fin (nf d) (std p)) _ q1 q6
      have q9 := Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q1)
      exact Transfer.finish _ _ (Transfer.tr_not _ _ q9) (fun (q10 : ShelfModel.Sample) => q0)))
  exact h

example (u : Setup) (A : HMatrix u.params.L u.params.L u.d.K) :
    u.params.mat := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) u.d.K) (fun ρ => Matrix
      ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) u.d.K) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix
      ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) u.d.K) (HMatrix (Setup.params u).L (Setup.params u).L u.d.K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) A) (Params.mat (Setup.params u)) (by
                        (set_option backward.isDefEq.respectTransparency false in
                         let q6 := (Setup.params u).L
                         let q16 := HMatrix q6 q6 u.d.K
                         have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 u.d.S q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ u.d.S _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _
                           (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q2 i × q4 i) q10 q9 :);
                           have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 u.d.K) _ _ q11 :); have q26 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Matrix (q2 (q13.run i) × q4 (q13.run i)) (q2
                           (q13.run i) × q4 (q13.run i)) u.d.K) (q15 : Rep q13.stage A q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q13.run i))
                           (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q13.run i)) q17 (Rep.reidx q5 q13) :);
                           have q19 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) u.d.K) q16 _ A _ q14 q18 q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _
                           (fun i => q2 (q13.run i) × q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13)) (Rep.reidx q5 q13))) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => q2
                           (q13.run i) × q4 (q13.run i)) q20 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage)
                           (Rep.reidx q3 q13)) (Rep.reidx q5 q13))) :); have q22 := (@Transfer.tr_std q13.stage StationField (field u.d) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _
                           ((Setup.params u).k) _ (fun i => field u.d) q21 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q23 :); have q25 := (@Transfer.Prog.fits q13.stage
                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) u.d.K) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) u.d.K) (fun ρ => ρ.2) (Transfer.Prog.push
                           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) u.d.K) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) A) (Params.mat (Setup.params u)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run i)⟩, q4
                           (q13.run i)⟩, q14 i⟩) q19 q24 :); (Transfer.doneBase q13.stage _ q25 :) :); (Transfer.discharge _ _ q16 _ _ q12 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                         exact Transfer.doneClose _ _ q31))

end OAI.NumberTheory.ShaFiniteness.Init
