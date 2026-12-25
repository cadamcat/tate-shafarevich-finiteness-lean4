-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.SendB
public import OAI.NumberTheory.ShaFiniteness.Op.Clear

/-!
# Local branch representatives
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

open Classical
variable (u : Setup) {p : Nat.Primes}

def focus (v : FinEmb u.d.K p) (A : u.params.branch) :
    u.params.localMat (std p) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K)) (fun ρ =>
      FinEmb (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) (fun ρ w => if w = v then
      (delta% ρ.2) else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (Params.branch
      (params u)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) A)
      (Params.localMat (params u) (std p)) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      let q4 := GermKit.U.standard Type
                                      let q7 := params u
                                      let q8 := q7.k
                                      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
                                      let q11 := q7.L
                                      have q48 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.Gal q8) _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
                                        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q46 := (fun
                                        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun
                                        (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => field u.d) q16
                                        (@Transfer.tr_std q1 StationField (field u.d)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q10 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q42 := (fun
                                        (q21 : Reidx q1) (q22 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q21.run i) × q5 (q21.run i)) (q2 (q21.run i) × q5 (q21.run i)) (field u.d).K) (q23 : Rep q21.stage A q22) =>
                                        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21) :); have q25 := (Transfer.Prog.models_push _
                                        (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q21.run i)) q24 (Rep.reidx q6 q21) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2)
                                        (field u.d).K) (Params.branch q7) _ A _ q22 q25 q23 :); have q27 := (@Transfer.tr_std q21.stage StationField (field u.d) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                        (fixed StationField) _ q8 _ (fun i => field u.d) (@Transfer.Prog.models_empty q21.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i =>
                                        p) q28 (@Transfer.tr_std q21.stage Nat.Primes p) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                        (NF.fin q8 (std p)) _ (fun i => FinEmb (field u.d).K p) (@Transfer.Prog.models_empty q21.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2
                                        (q21.run i) × q5 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                                        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21)) (Rep.reidx q6 q21))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2
                                        (q21.run i) × q5 (q21.run i)) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21)) (Rep.reidx q6 q21))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i =>
                                        field u.d) q33 q27 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.Gal q8) _ (fun i =>
                                        Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i =>
                                        Matrix (q2 (q21.run i) × q5 (q21.run i)) (q2 (q21.run i) × q5 (q21.run i)) (field u.d).K) q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :);
                                        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.branch q7) _ (fun i => Gal((field u.d).K/ℚ) → Matrix (q2 (q21.run i) × q5 (q21.run i)) (q2 (q21.run i) × q5 (q21.run i))
                                        (field u.d).K) q31 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (@Transfer.Prog.fits q21.stage
                                        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)) (fun ρ => FinEmb (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix
                                        (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (fun ρ w => if w = v then ρ.2 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2)
                                        (ρ.1.2 × ρ.2) (field u.d).K) (Params.branch q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) A)
                                        (Params.localMat q7 (std p)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q21.run i)⟩, q5 (q21.run i)⟩, q22 i⟩) q26 q40 :); (Transfer.doneBase q21.stage _ q41 :) :); (Transfer.discharge _ _
                                        (Params.branch q7) _ _ q20 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
                                      exact Transfer.doneClose _ _ q48))

def part (v : FinEmb u.d.K p) (A : u.d.Bop) := u.focus v (u.sendB A)

theorem at_apply {v : FinEmb u.d.K p} {A : u.d.Bop}
    (h : A.IntegralAt v) (σ : u.params.k.Gal) :
    (Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2))
       ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K)) (fun ρ => ∀ (i j : (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)), ‖DFunLike.coe v (DFunLike.coe
       (delta% (delta% ρ.1).2) ((delta% ρ.2) (delta% (delta% ρ.1).2) i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix
      ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) ((delta% (delta% (delta% ρ.1).1).2) × (delta% (delta% ρ.1).2)) (field u.d).K) (Params.branch (params u)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
      (fun ρ => Gal((field u.d).K/ℚ)) (NF.Gal (params u).k) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
      (delta% u.h.1)) (delta% u.d.5)) σ) (sendB u A))) := by
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  have a := u.send_at (h τ)
  rw [←u.sendB_apply] at a
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), (∀ (i j : capture × capture_1), ‖DFunLike.coe (Script.emb u.d v τ)
     (capture_2 τ i j)‖ ≤ 1) → ∀ (i j : capture × capture_1), ‖DFunLike.coe v (DFunLike.coe τ (capture_2 τ i j))‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := (params u).k
      let q8 := NF.Gal q7
      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q11 := (params u).L
      let q19 := Params.mat (params u)
      have q42 := primeFact p
      have q43 := FinEmb._proof_1 p
      have q44 := FinEmb._proof_2 p
      have q45 := FinEmb._proof_3 p
      have q65 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q63 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q61 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i)
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q7 _ (fun i => field u.d) q16 (@Transfer.tr_std q1 StationField (field u.d)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q10 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
        have q59 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) (q24 : Rep q22.stage (sendB u A) q23) =>
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _
        (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ _ _))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run i)) q26 (Rep.reidx q6 q22) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q22.run i) × q5 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _
        (fun i => q2 (q22.run i) × q5 (q22.run i)) q29 q28 :); have q31 := (@Transfer.tr_std q22.stage StationField (field u.d) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i =>
        field u.d) q30 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 (q22.run i) × q5
        (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) q25 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q19) _ (sendB u A) _ q23 q34 q24 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (br._proof_1 u τ) _ (@Transfer.Prog.models_empty q22.stage) :); have q37 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q19) (sendB u A))
        (br u τ) (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K⟩, q23 i⟩) (fun i => τ) q35 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q8 q19 (sendB u A) (br u τ)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run i)) q39 (Rep.reidx q6 q22) :); have q41 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix
        (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) (ieval (sendB u A) (br u τ)) (fun i =>
        ⟨⟨PUnit.unit, q2 (q22.run i)⟩, q5 (q22.run i)⟩) (fun i => q23 i τ) q40 q38 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2 × ρ.1.2), ‖DFunLike.coe (Script.emb u.d v τ) (ρ.2 i j)‖ ≤ 1) _ _ q41 :);
        have q58 := (fun (q47 : Reidx q22.stage) (q48 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q22.run (q47.run i)) × q5 (q22.run (q47.run i))), ‖DFunLike.coe (Script.emb u.d v τ) (q23 (q47.run i) τ i_1 j)‖ ≤ 1) =>
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (br._proof_1 u τ) _ (@Transfer.Prog.models_empty q47.stage) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q47.run i)))
        (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q3 q22) q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run (q47.run i))) q50 (Rep.reidx (Rep.reidx q6 q22) q47) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q8 _ (br u τ) _ (fun i => τ) q51 q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2)
        (field u.d).K) (Params.branch (params u)) _ (sendB u A) _ (fun i => q23 (q47.run i)) q52 (@Rep.reidx _ _ _ _ q23 q24 q47) :); have q54 := (@Transfer.Prog.tr_readProp q47.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K)) (fun ρ => ∀ (i j : ρ.1.1.1.2 × ρ.1.1.2), ‖DFunLike.coe v
        (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K)
        (Params.branch (params u)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ)) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty u.h.I) u.d.S) (br u τ)) (sendB u A)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run (q47.run i))⟩, q5 (q22.run (q47.run i))⟩, τ⟩, q23 (q47.run i)⟩) q53 :); have q56 := (fun (q55 : ShelfModel.Sample) => q0 _ _ _
        (q48 q55) :); (Transfer.doneBase q47.stage _ (Transfer.finish _ _ q54 q56) :) :); (Transfer.dischargeProof _ _ _ a _ q46 q58 :) :); (Transfer.discharge _ _ (Params.branch (params u)) _ _ q21 q59 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :)
      exact Transfer.doneClose _ _ q65); clear a; intro capture capture capture a); exact a

theorem part_ok {v : FinEmb u.d.K p} {A : u.d.Bop} (h : A.IntegralAt v) :
    u.params.OkLocal (u.part v A) := by
  have a := u.at_apply h
  unfold part
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), (∀ (σ : Gal((field u.d).K/ℚ)) (i j : capture × capture_1), ‖DFunLike.coe v (DFunLike.coe σ
     (capture_2 σ i j))‖ ≤ 1) → ∀ (v_1 : FinEmb (field u.d).K p) (σ : Gal((field u.d).K/ℚ)) (i j : capture × capture_1), ‖DFunLike.coe v_1 (DFunLike.coe σ ((fun w => if w = v then capture_2 else 0) v_1 σ i j))‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := params u
      let q8 := q7.k
      let q9 := NF.Gal q8
      have q10 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q12 := q7.L
      let q25 := Params.branch q7
      let q26 := sendB u A
      have q35 := primeFact p
      have q36 := FinEmb._proof_1 p
      have q37 := FinEmb._proof_2 p
      have q38 := FinEmb._proof_3 p
      have q92 := fun (q51 : ShelfModel.Stage) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q51) (@Transfer.Prog.rep_readType q51 _ _ _ _
        (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q51) (@Transfer.tr_std q51 _ _))) :); have q90 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q51 u.h.I q52) =>
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q52 (@Transfer.Prog.models_empty q51) q53 :); have q88 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q51 u.d.S q54) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q54 q57 q55 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
        (fun i => q52 i × q54 i) (@Transfer.Prog.models_empty q51) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q52 i × q54 i) q60 q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q8 _ (fun i => field u.d) q61 (@Transfer.tr_std q51 StationField (field u.d)) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q52 i × q54 i) (q52 i × q54 i) (field u.d).K) q56 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :);
        have q87 := (fun (q66 : Reidx q51) (q67 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q52 (q66.run i) × q54 (q66.run i)) (q52 (q66.run i) × q54 (q66.run i)) (field u.d).K) (q68 : Rep q66.stage q26 q67) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q52 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q53 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q54 (q66.run i)) q69 (Rep.reidx q55 q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25 _ q26 _ q67 q70 q68 :);
        have q72 := (@Transfer.tr_std q66.stage StationField (field u.d) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => field u.d) (@Transfer.Prog.models_empty q66.stage) q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q73 (@Transfer.tr_std q66.stage Nat.Primes p) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FinEmb ρ.1.2.K ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.fin q8 (std p)) _ (fun i => FinEmb (field u.d).K p) (@Transfer.Prog.models_empty q66.stage) q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q52 (q66.run i) × q54 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q53 q66)) (Rep.reidx q55 q66))) :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q12 _ (fun i => q52 (q66.run i) × q54 (q66.run i)) q77 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q53 q66)) (Rep.reidx q55 q66))) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => field u.d) q78 q72 :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q73) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q52 (q66.run i) × q54 (q66.run i)) (q52 (q66.run i) × q54 (q66.run i))
        (field u.d).K) q81 q80 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => Gal((field u.d).K/ℚ) → Matrix (q52
        (q66.run i) × q54 (q66.run i)) (q52 (q66.run i) × q54 (q66.run i)) (field u.d).K) q76 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q66.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)) (fun ρ => FinEmb (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2)
        (field u.d).K) (fun ρ w => if w = v then ρ.2 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) q26) (Params.localMat q7 (std p)) (fun i => ⟨⟨⟨PUnit.unit, q52 (q66.run i)⟩, q54
        (q66.run i)⟩, q67 i⟩) q71 q85 :); (Transfer.doneBase q66.stage _ q86 :) :); (Transfer.discharge _ _ q25 _ _ q65 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q90 :)
      have q105 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q103 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q101 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ q5 q13 q6 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 i × q5 i)
        (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 i × q5 i) q16 q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q8 _ (fun i => field u.d) q17 (@Transfer.tr_std q1 StationField (field u.d)) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q11 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
        have q100 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) (q24 : Rep q22.stage q26 q23) => have q40 := (fun
        (q27 : Obj.El q9) (q28 : Reidx q22.stage) (q29 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q30 : Rep q28.stage q27 q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q28.run i)))
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q22) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run (q28.run i))) q31 (Rep.reidx (Rep.reidx q6 q22) q28) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q9 _ q27 _ q29 q32 q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2)
        (field u.d).K) q25 _ q26 _ (fun i => q23 (q28.run i)) q33 (@Rep.reidx _ q25 _ q26 q23 q24 q28) :); (@Transfer.Prog.tr_readProp q28.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K)) (fun ρ => ∀ (i j : ρ.1.1.1.2 × ρ.1.1.2), ‖DFunLike.coe v
        (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) q25
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ)) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty u.h.I) u.d.S) q27) q26) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run (q28.run i))⟩, q5 (q22.run (q28.run i))⟩, q29 i⟩, q23 (q28.run i)⟩) q34 :) :); have q41 := (Transfer.tr_all q9 _ (fun σ =>
        Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K)) (fun ρ =>
        ∀ (i j : ρ.1.1.1.2 × ρ.1.1.2), ‖DFunLike.coe v (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix
        (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ)) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) σ) q26)) (fun i σ => ∀ (i_1 j : q2 (q22.run i) × q5 (q22.run i)), ‖DFunLike.coe v (DFunLike.coe σ (q23 i σ i_1 j))‖ ≤ 1)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q40 :); have q99 := (fun (q42 : Reidx q22.stage)
        (q43 : ∀ (i : ShelfModel.Sample) (σ : Gal((field u.d).K/ℚ)) (i_1 j : q2 (q22.run (q42.run i)) × q5 (q22.run (q42.run i))), ‖DFunLike.coe v (DFunLike.coe σ (q23 (q42.run i) σ i_1 j))‖ ≤ 1) => have q44 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q22) q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5
        (q22.run (q42.run i))) q44 (Rep.reidx (Rep.reidx q6 q22) q42) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (@Transfer.tr_std q42.stage StationField (field u.d) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7.k _ (fun i => field u.d) (@Transfer.Prog.models_empty q42.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ (std p) _ (fun i => p) q48 (@Transfer.tr_std q42.stage Nat.Primes p) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.L _ (fun i => q2 (q22.run (q42.run i)) × q5 (q22.run
        (q42.run i))) q49 q46 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ (@Transfer.Prog.models_push _ _ _ q25 _ q26 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q3 q22) q42)) (Rep.reidx (Rep.reidx q6 q22) q42)) (@Rep.reidx _ q25 _ q26 q23 q24 q42)) :); have q94 := (@Transfer.Prog.models_push q42.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Params.localMat q7 (std p)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q8) (std p)) q12) (focus u v q26) (fun i => ⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, q2 (q22.run (q42.run i)) × q5 (q22.run (q42.run i))⟩) (fun i w => if w = v then q23 (q42.run i) else 0) q50 q93 :);
        have q95 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (σ : Gal(ρ.1.1.1.2.K/ℚ)) (i j : ρ.1.2), ‖DFunLike.coe v (DFunLike.coe σ (ρ.2 v σ i j))‖ ≤ 1) _ _ q94 :); have q97 := (fun
        (q96 : ShelfModel.Sample) => q0 _ _ _ (q43 q96) :); have q98 := (Transfer.finish (Params.OkLocal q7 (focus u v q26)) _ q95 q97 :); (Transfer.doneBase q42.stage _ q98 :) :); (Transfer.dischargeProof _ _ _ a _ q41 q99 :) :);
        (Transfer.discharge _ _ q25 _ _ q21 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :)
      exact Transfer.doneClose _ _ q105); clear a; intro capture capture capture a)
  intro w σ i j
  dsimp only
  split; subst w; exact a ..
  simp

theorem atPrime_ok {A : u.d.Bop} (h : ∀ v : FinEmb u.d.K p, A.IntegralAt v) :
    u.params.OkLocal (u.params.atPrime (std p) (u.sendB A)) := by
  have a : ∀ v : u.params.k.fin (std p), ∀ σ : u.params.k.Gal,
      (Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix
         ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) (field u.d).K)) (fun ρ =>
         ∀ (i j : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)), ‖DFunLike.coe (delta% (delta% (delta% ρ.1).1).2) (DFunLike.coe (delta% (delta% ρ.1).2) ((delta% ρ.2)
         (delta% (delta% ρ.1).2) i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix
        ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% ρ.1).1).2)) (field u.d).K) (Params.branch (params u)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) (fun ρ => Gal((field u.d).K/ℚ)) (NF.Gal (params u).k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb (field u.d).K p) (NF.fin
        (params u).k (std p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1))
        (delta% u.d.5)) v) σ) (sendB u A))) := by
    intro v σ
    obtain ⟨w,rfl⟩ := u.std_fin p v
    have a := u.at_apply (h w) σ
    (suffices q0 : ∀ (capture capture_1 : Type) (σ : Gal((field u.d).K/ℚ)) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), (∀ (i j : capture × capture_1), ‖DFunLike.coe w
       (DFunLike.coe σ (capture_2 σ i j))‖ ≤ 1) → ∀ (i j : capture × capture_1), ‖DFunLike.coe w (DFunLike.coe σ (capture_2 σ i j))‖ ≤ 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q7 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
        let q9 := params u
        let q10 := q9.k
        let q11 := NF.Gal q10
        have q29 := primeFact p
        have q30 := FinEmb._proof_1 p
        have q31 := FinEmb._proof_2 p
        have q32 := FinEmb._proof_3 p
        have q55 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q10 _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q53 := (fun (q2 : ShelfModel.Sample → Type)
          (q3 : Rep q1 u.h.I q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q51 := (fun (q4 : ShelfModel.Sample → Type)
          (q5 : Rep q1 u.d.S q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
          have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9.L _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q9.L _ (fun i => q2 i × q4 i) q16 q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q10 _ (fun i => field u.d) q17 (@Transfer.tr_std q1 StationField
          (field u.d)) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat q9) _ (fun i => Matrix
          (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) q12 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q49 := (fun (q6 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q8 : Rep q1 σ q6) =>
          have q47 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run i) × q4 (q22.run i)) (q2 (q22.run i) × q4 (q22.run i)) (field u.d).K) (q24 : Rep q22.stage (sendB u A) q23) =>
          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :); have q26 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q22.run i)) q25 (Rep.reidx q5 q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q11 _ σ _ (fun i => q6 (q22.run i)) q26
          (Rep.reidx q8 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (Params.branch q9) _ (sendB u A) _ q23 q27 q24 :);
          have q33 := (@Transfer.Prog.tr_readProp q22.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K)) (fun ρ =>
          ∀ (i j : ρ.1.1.1.2 × ρ.1.1.2), ‖DFunLike.coe w (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix
          (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field u.d).K) (Params.branch q9) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ)) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) σ) (sendB u A)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q22.run i)⟩, q4 (q22.run i)⟩, q6
          (q22.run i)⟩, q23 i⟩) q28 :); have q46 := (fun (q34 : Reidx q22.stage) (q35 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q22.run (q34.run i)) × q4 (q22.run (q34.run i))), ‖DFunLike.coe w (DFunLike.coe (q6 (q22.run (q34.run i))) (q23
          (q34.run i) (q6 (q22.run (q34.run i))) i_1 j))‖ ≤ 1) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (fin._proof_1 u.d p w) _ (@Transfer.Prog.models_empty q34.stage) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q22.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q3 q22) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q22.run (q34.run i))) q37 (Rep.reidx (Rep.reidx q5 q22) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => FinEmb (field u.d).K p) (NF.fin q10 (std p)) _ (fin u.d p w) _
          (fun i => w) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q11 _ σ _ (fun i => q6 (q22.run (q34.run i))) q39 (@Rep.reidx _ q11 _ σ _ (Rep.reidx q8 q22) q34) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.1.2 × ρ.1.1.2) (ρ.1.1.1.2 × ρ.1.1.2) (field u.d).K) (Params.branch q9) _ (sendB u A) _ (fun i => q23 (q34.run i)) q40
          (@Rep.reidx _ _ _ _ q23 q24 q34) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2 (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ ≤ 1) _ _ q41 :); have q44 := (fun
          (q43 : ShelfModel.Sample) => q0 _ _ _ _ (q35 q43) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q42 q44) :) :); (Transfer.dischargeProof _ _ _ a _ q33 q46 :) :); (Transfer.discharge _ _
          (Params.branch q9) _ _ q21 q47 :) :); (Transfer.dischargeFixed _ _ q11 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
          (@Transfer.tr_std q1 _ _))) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :)
        exact Transfer.doneClose _ _ q55); clear σ a; intro capture capture σ capture a); exact a
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), (∀ (v : FinEmb (field u.d).K p) (σ : Gal((field u.d).K/ℚ))
     (i j : capture × capture_1), ‖DFunLike.coe v (DFunLike.coe σ (capture_2 σ i j))‖ ≤ 1) → ∀ (v : FinEmb (field u.d).K p) (σ : Gal((field u.d).K/ℚ)) (i j : capture × capture_1), ‖DFunLike.coe v (DFunLike.coe σ ((fun x =>
     capture_2) v σ i j))‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := params u
      let q7 := q6.k
      let q8 := NF.Gal q7
      have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q28 := NF.fin q7 (std p)
      have q41 := primeFact p
      have q42 := FinEmb._proof_1 p
      have q43 := FinEmb._proof_2 p
      have q44 := FinEmb._proof_3 p
      have q72 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q70 := (fun (q2 : ShelfModel.Sample → Type)
        (q3 : Rep q1 u.h.I q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q68 := (fun (q4 : ShelfModel.Sample → Type)
        (q5 : Rep q1 u.d.S q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q11 q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6.L _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q6.L _ (fun i => q2 i × q4 i) q14 q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => field u.d) q15 (@Transfer.tr_std q1 StationField
        (field u.d)) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat q6) _ (fun i => Matrix
        (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) q10 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q66 := (fun (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2
        (q20.run i) × q4 (q20.run i)) (q2 (q20.run i) × q4 (q20.run i)) (field u.d).K) (q22 : Rep q20.stage (sendB u A) q21) => have q23 := (@Transfer.tr_std q20.stage StationField (field u.d) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => field u.d) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q24
        (@Transfer.tr_std q20.stage Nat.Primes p) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q25 :); have q48 := (fun (q27 : Obj.El q28) (q29 : Reidx q20.stage) (q30 : ShelfModel.Sample → FinEmb
        (field u.d).K p) (q31 : Rep q29.stage q27 q30) => have q46 := (fun (q32 : Obj.El q8) (q33 : Reidx q29.stage) (q34 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q35 : Rep q33.stage q32 q34) => have q36 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q20.run (q29.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q20) q29) q33) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q20.run (q29.run (q33.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q5 q20) q29) q33) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => FinEmb (field u.d).K p) q28 _ q27 _ (fun i => q30 (q33.run i)) q37 (@Rep.reidx _ q28 _ q27 q30 q31 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Gal((field u.d).K/ℚ)) q8 _ q32 _ q34 q38 q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.1.2 × ρ.1.1.2) (ρ.1.1.1.2 × ρ.1.1.2) (field u.d).K) (Params.branch q6) _ (sendB u A) _
        (fun i => q21 (q29.run (q33.run i))) q39 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q21 q22 q29) q33) :); (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2 (DFunLike.coe ρ.1.2
        (ρ.2 ρ.1.2 i j))‖ ≤ 1) _ _ q40 :) :); (Transfer.tr_all q8 _ (fun σ => Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix
        (ρ.1.1.1.2 × ρ.1.1.2) (ρ.1.1.1.2 × ρ.1.1.2) (field u.d).K)) (fun ρ => ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2 (DFunLike.coe ρ.1.2 (ρ.2 ρ.1.2 i j))‖ ≤ 1) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.1.2 × ρ.1.1.2) (ρ.1.1.1.2 × ρ.1.1.2) (field u.d).K) (Params.branch q6)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) (fun ρ => Gal((field u.d).K/ℚ)) q8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb (field u.d).K p) q28
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) q27) σ) (sendB u A))) (fun i σ =>
        ∀ (i_1 j : q2 (q20.run (q29.run i)) × q4 (q20.run (q29.run i))), ‖DFunLike.coe (q30 i) (DFunLike.coe σ (q21 (q29.run i) σ i_1 j))‖ ≤ 1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q7 _ _
        (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q46 :) :); have q49 := (Transfer.tr_all q28 _ (fun v => ∀ (σ : Obj.El q8), Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb
        (field u.d).K p) × Gal((field u.d).K/ℚ)) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.1.2 × ρ.1.1.2) (ρ.1.1.1.2 × ρ.1.1.2) (field u.d).K)) (fun ρ => ∀ (i j : ρ.1.1.1.1.2 × ρ.1.1.1.2), ‖DFunLike.coe ρ.1.1.2 (DFunLike.coe ρ.1.2
        (ρ.2 ρ.1.2 i j))‖ ≤ 1) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) × Gal((field u.d).K/ℚ)) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.1.2 × ρ.1.1.2) (ρ.1.1.1.2 × ρ.1.1.2)
        (field u.d).K) (Params.branch q6) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × FinEmb (field u.d).K p) (fun ρ => Gal((field u.d).K/ℚ)) q8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb
        (field u.d).K p) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty u.h.I) u.d.S) v) σ)
        (sendB u A))) (fun i v => ∀ (σ : Gal((field u.d).K/ℚ)) (i_1 j : q2 (q20.run i) × q4 (q20.run i)), ‖DFunLike.coe v (DFunLike.coe σ (q21 i σ i_1 j))‖ ≤ 1) q26 q48 :); have q65 := (fun (q50 : Reidx q20.stage)
        (q51 : ∀ (i : ShelfModel.Sample) (v : FinEmb (field u.d).K p) (σ : Gal((field u.d).K/ℚ)) (i_1 j : q2 (q20.run (q50.run i)) × q4 (q20.run (q50.run i))), ‖DFunLike.coe v (DFunLike.coe σ (q21 (q50.run i) σ i_1 j))‖ ≤ 1) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q20.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx (Rep.reidx q3 q20) q50) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q20.run (q50.run i))) q52 (Rep.reidx (Rep.reidx q5 q20) q50) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (@Transfer.tr_std q50.stage StationField (field u.d) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q6.k _ (fun i => field u.d)
        (@Transfer.Prog.models_empty q50.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q56 (@Transfer.tr_std q50.stage Nat.Primes p) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6.L _ (fun i => q2 (q20.run (q50.run i)) × q4 (q20.run (q50.run i))) q57 q54 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.atPrime._proof_1 q6 (std p) (sendB u A)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q58 (@Rep.reidx _ _ _ _ q21 q22 q50)) :); have q60 := (@Transfer.Prog.models_push q50.stage
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Params.localMat q6 (std p)) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q7) (std p)) q6.L) (Params.atPrime q6 (std p) (sendB u A)) (fun i => ⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, q2 (q20.run (q50.run i)) × q4 (q20.run (q50.run i))⟩) (fun i x => q21
        (q50.run i)) q58 q59 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (σ : Gal(ρ.1.1.1.2.K/ℚ)) (i j : ρ.1.2), ‖DFunLike.coe v (DFunLike.coe σ (ρ.2 v σ i j))‖ ≤ 1) _ _ q60 :); have q63 := (fun
        (q62 : ShelfModel.Sample) => q0 _ _ _ (q51 q62) :); have q64 := (Transfer.finish (Params.OkLocal q6 (Params.atPrime q6 (std p) (sendB u A))) _ q61 q63 :); (Transfer.doneBase q50.stage _ q64 :) :);
        (Transfer.dischargeProof _ _ _ a _ q49 q65 :) :); (Transfer.discharge _ _ (Params.branch q6) _ _ q19 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q70 :)
      exact Transfer.doneClose _ _ q72); clear a; intro capture capture capture a); exact a

theorem at_inertia {v : FinEmb u.d.K p} {A : u.d.Bop} (h : A.BlockConst v)
    (g σ : u.params.k.Gal) :
    (Transfer.Prog.readProp ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2))
       (field u.d).K)) × Gal((field u.d).K/ℚ)) (fun ρ => IsInertia v (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% ρ.1).2)
       ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) * (delta% ρ.2)) = (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
      ((ρ : (_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K)) (fun ρ => Gal((field u.d).K/ℚ))
      (NF.Gal (params u).k) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2))
      (field u.d).K) (Params.branch (params u)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Gal((field u.d).K/ℚ)) (NF.Gal (params u).k) Transfer.Prog.empty g) (delta% u.h.1)) (delta% u.d.5)) (sendB u A)) σ)) := by
  obtain ⟨k,rfl⟩ := u.br_surj g
  obtain ⟨τ,rfl⟩ := u.br_surj σ
  by_cases e : IsInertia v k
  · have b : u.d.Block v (k*τ) τ := by simpa [Script.Block]
    have a := congrArg u.send (h _ _ b)
    rw [←u.sendB_apply, ←u.sendB_apply] at a
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), capture_2 (k * τ) = capture_2 τ → IsInertia v k → capture_2 (k * τ) = capture_2 τ from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q7 := (params u).k
        let q8 := NF.Gal q7
        have q9 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
        let q11 := (params u).L
        let q19 := Params.mat (params u)
        let q25 := sendB u A
        have q26 := Script.Br._proof_1 u.d
        have q54 := Script.numberField u.d
        have q66 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q62 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q13 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ u.d.S _ q5 q12 q6 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i)
          (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 i × q5 i) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ q7 _ (fun i => field u.d) q16 (@Transfer.tr_std q1 StationField (field u.d)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q17 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q10 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
          have q60 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) (q24 : Rep q22.stage q25 q23) =>
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ _ _))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run i))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q3 q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run i)) q28 (Rep.reidx q6 q22) :); have q30 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q22.run i) × q5 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) q30 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => q2 (q22.run i) × q5 (q22.run i)) q31 q30 :); have q33 := (@Transfer.tr_std q22.stage StationField (field u.d) :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => field u.d) q32 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) q27 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr q8 q19) _ q25 _ q23 q36 q24 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (br._proof_1 u (k * τ)) _ (@Transfer.Prog.models_empty q22.stage) :); have q39 := (@Transfer.Prog.models_push q22.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q19) q25) (br u (k * τ)) (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i))
          (field u.d).K⟩, q23 i⟩) (fun i => k * τ) q37 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q8 q19 q25 (br u (k * τ))) _ q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (br._proof_1 u τ) _
          (@Transfer.Prog.models_empty q22.stage) :); have q42 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q8 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q8 q19) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q8) q19) q25) (br u τ)
          (fun i => ⟨⟨⟨PUnit.unit, Gal((field u.d).K/ℚ)⟩, Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K⟩, q23 i⟩) (fun i => τ) q37 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q8 q19 q25 (br u τ)) _ q42 :); have q44 := (Transfer.tr_eq _ _ (ieval q25 (br u (k * τ))) (ieval q25 (br u τ)) _ _ q40 q43 :); have q59 := (fun (q45 : Reidx q22.stage) (q46 : ∀ (i : ShelfModel.Sample), q23
          (q45.run i) (k * τ) = q23 (q45.run i) τ) => have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (br._proof_1 u k) _ (@Transfer.Prog.models_empty q45.stage) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Gal((field u.d).K/ℚ)) q8 _ (br u k) _ (fun i => k) (@Transfer.Prog.models_empty q45.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q45.run i))) q48 (Rep.reidx
          (Rep.reidx q3 q22) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run (q45.run i))) q49 (Rep.reidx (Rep.reidx q6 q22) q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
          Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) (Params.branch (params u)) _ q25 _ (fun i => q23 (q45.run i)) q50 (@Rep.reidx _ _ _ q25 q23 q24 q45) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (br._proof_1 u τ) _ (@Transfer.Prog.models_empty q45.stage) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q8 _ (br u τ) _ (fun i => τ) q51 q52 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          IsInertia v ρ.1.1.1.1.2 → ρ.1.2 (ρ.1.1.1.1.2 * ρ.2) = ρ.1.2 ρ.2) _ _ q53 :); have q57 := (fun (q56 : ShelfModel.Sample) => q0 _ _ _ (q46 q56) :); (Transfer.doneBase q45.stage _ (Transfer.finish _ _ q55 q57) :) :);
          (Transfer.dischargeProof _ _ _ a _ q44 q59 :) :); (Transfer.discharge _ _ (Params.branch (params u)) _ _ q21 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
        exact Transfer.doneClose _ _ q66); clear a; intro capture capture capture a); exact fun _ => a
  · (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), IsInertia v k → capture_2 (k * τ) = capture_2 τ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := params u
        let q7 := NF.Gal q6.k
        have q8 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
        have q29 := Script.numberField u.d
        have q41 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1)
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q39 := (fun (q2 : ShelfModel.Sample → Type)
          (q3 : Rep q1 u.h.I q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q37 := (fun (q4 : ShelfModel.Sample → Type)
          (q5 : Rep q1 u.d.S q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.d.S _ q4 q10 q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6.L _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q6.L _ (fun i => q2 i × q4 i) q13 q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q6.k _ (fun i => field u.d) q14 (@Transfer.tr_std q1 StationField
          (field u.d)) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat q6) _ (fun i => Matrix
          (q2 i × q4 i) (q2 i × q4 i) (field u.d).K) q9 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q35 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix
          (q2 (q19.run i) × q4 (q19.run i)) (q2 (q19.run i) × q4 (q19.run i)) (field u.d).K) (q21 : Rep q19.stage (sendB u A) q20) => have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (br._proof_1 u k) _
          (@Transfer.Prog.models_empty q19.stage) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q7 _ (br u k) _ (fun i => k) (@Transfer.Prog.models_empty q19.stage) q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ u.h.I _ (fun i => q2 (q19.run i)) q23 (Rep.reidx q3 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ u.d.S _ (fun i => q4 (q19.run i)) q24 (Rep.reidx q5 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)
          (Params.branch q6) _ (sendB u A) _ q20 q25 q21 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (br._proof_1 u τ) _ (@Transfer.Prog.models_empty q19.stage) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Gal((field u.d).K/ℚ)) q7 _ (br u τ) _ (fun i => τ) q26 q27 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => IsInertia v ρ.1.1.1.1.2 → ρ.1.2 (ρ.1.1.1.1.2 * ρ.2) = ρ.1.2 ρ.2) _ _ q28 :); have q33 := (fun
          (q31 : ShelfModel.Sample) => q0 (q2 (q19.run q31)) (q4 (q19.run q31)) (q20 q31) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q30 q33) :) :); (Transfer.discharge _ _ (Params.branch q6) _ _ q18 q35 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :)
        exact Transfer.doneClose _ _ q41); intro capture capture capture); exact fun hk => (e hk).elim

theorem part_coherent {v : FinEmb u.d.K p} {A : u.d.Bop} (h : A.BlockConst v) :
    (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (FinEmb (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K)) (fun ρ =>
       ∀ (w : FinEmb (field u.d).K p) (g : Gal((field u.d).K/ℚ)) (σ : Gal((field u.d).K/ℚ)), IsInertia w g → (delta% ρ.2) w (g * σ) = (delta% ρ.2) w σ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb
      (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix ((delta% (delta% ρ.1).2) × (delta% ρ.2)) ((delta% (delta% ρ.1).2) × (delta% ρ.2)) (field u.d).K) (Params.localMat (params u) (std p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% u.h.1)) (delta% u.d.5)) (part u v A))) := by
  have a := u.at_inertia h
  unfold part
  (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), (∀ (g σ : Gal((field u.d).K/ℚ)), IsInertia v g → capture_2
     (g * σ) = capture_2 σ) → ∀ (w : FinEmb (field u.d).K p) (g : Gal((field u.d).K/ℚ)) (σ : Gal((field u.d).K/ℚ)), IsInertia w g → (fun w => if w = v then capture_2 else 0) w (g * σ) = (fun w => if w = v then capture_2 else 0) w σ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q7 := params u
      let q8 := q7.k
      let q9 := NF.Gal q8
      have q10 := NF.Gal._proof_1 (⟨PUnit.unit, field u.d⟩)
      let q12 := q7.L
      let q25 := Params.branch q7
      let q26 := sendB u A
      have q40 := Script.numberField u.d
      have q92 := fun (q51 : ShelfModel.Stage) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q51) (@Transfer.Prog.rep_readType q51 _ _ _ _
        (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty q51) (@Transfer.tr_std q51 _ _))) :); have q90 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q51 u.h.I q52) =>
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q52 (@Transfer.Prog.models_empty q51) q53 :); have q88 := (fun (q54 : ShelfModel.Sample → Type) (q55 : Rep q51 u.d.S q54) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q54 q57 q55 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
        (fun i => q52 i × q54 i) (@Transfer.Prog.models_empty q51) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q52 i × q54 i) q60 q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ q8 _ (fun i => field u.d) q61 (@Transfer.tr_std q51 StationField (field u.d)) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q62 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q52 i × q54 i) (q52 i × q54 i) (field u.d).K) q56 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :);
        have q87 := (fun (q66 : Reidx q51) (q67 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q52 (q66.run i) × q54 (q66.run i)) (q52 (q66.run i) × q54 (q66.run i)) (field u.d).K) (q68 : Rep q66.stage q26 q67) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q52 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q53 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _
        (fun i => q54 (q66.run i)) q69 (Rep.reidx q55 q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25 _ q26 _ q67 q70 q68 :);
        have q72 := (@Transfer.tr_std q66.stage StationField (field u.d) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => field u.d) (@Transfer.Prog.models_empty q66.stage) q72 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q73 (@Transfer.tr_std q66.stage Nat.Primes p) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FinEmb ρ.1.2.K ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.fin q8 (std p)) _ (fun i => FinEmb (field u.d).K p) (@Transfer.Prog.models_empty q66.stage) q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q52 (q66.run i) × q54 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q53 q66)) (Rep.reidx q55 q66))) :); have q78 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q12 _ (fun i => q52 (q66.run i) × q54 (q66.run i)) q77 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q53 q66)) (Rep.reidx q55 q66))) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q8 _ (fun i => field u.d) q78 q72 :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q66.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q73) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q52 (q66.run i) × q54 (q66.run i)) (q52 (q66.run i) × q54 (q66.run i))
        (field u.d).K) q81 q80 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => Gal((field u.d).K/ℚ) → Matrix (q52
        (q66.run i) × q54 (q66.run i)) (q52 (q66.run i) × q54 (q66.run i)) (field u.d).K) q76 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q66.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)) (fun ρ => FinEmb (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2)
        (field u.d).K) (fun ρ w => if w = v then ρ.2 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty u.h.I) u.d.S) q26) (Params.localMat q7 (std p)) (fun i => ⟨⟨⟨PUnit.unit, q52 (q66.run i)⟩, q54
        (q66.run i)⟩, q67 i⟩) q71 q85 :); (Transfer.doneBase q66.stage _ q86 :) :); (Transfer.discharge _ _ q25 _ _ q65 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 1) Type) q90 :)
      have q98 := @NumberField.to_charZero _ _ q40
      have q109 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => Gal((field u.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q107 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q105 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ u.d.S _ q5 q13 q6 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 i × q5 i)
        (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => q2 i × q5 i) q16 q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q8 _ (fun i => field u.d) q17 (@Transfer.tr_std q1 StationField (field u.d)) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q7) _ (fun i => Matrix (q2 i × q5 i) (q2 i × q5 i) (field u.d).K) q11 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
        have q104 := (fun (q22 : Reidx q1) (q23 : (i : ShelfModel.Sample) → Gal((field u.d).K/ℚ) → Matrix (q2 (q22.run i) × q5 (q22.run i)) (q2 (q22.run i) × q5 (q22.run i)) (field u.d).K) (q24 : Rep q22.stage q26 q23) => have q44 := (fun
        (q27 : Obj.El q9) (q28 : Reidx q22.stage) (q29 : ShelfModel.Sample → Gal((field u.d).K/ℚ)) (q30 : Rep q28.stage q27 q29) => have q42 := (fun (q31 : Obj.El q9) (q32 : Reidx q28.stage) (q33 : ShelfModel.Sample → Gal((field u.d).K/ℚ))
        (q34 : Rep q32.stage q31 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ)) q9 _ q27 _ (fun i => q29 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q9 _ q27 q29 q30 q32) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q28.run (q32.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q3 q22) q28) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ u.d.S _ (fun i => q5 (q22.run (q28.run (q32.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q6 q22) q28) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2)
        (field u.d).K) q25 _ q26 _ (fun i => q23 (q28.run (q32.run i))) q37 (@Rep.reidx _ q25 _ q26 _ (@Rep.reidx _ q25 _ q26 q23 q24 q28) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Gal((field u.d).K/ℚ)) q9 _ q31 _ q33 q38 q34 :); (Transfer.Prog.tr_readProp _ (fun ρ => IsInertia v ρ.1.1.1.1.2 → ρ.1.2 (ρ.1.1.1.1.2 * ρ.2) = ρ.1.2 ρ.2) _ _ q39 :) :); (Transfer.tr_all q9 _ (fun σ => Transfer.Prog.readProp
        ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)) × Gal((field u.d).K/ℚ)) (fun ρ => IsInertia v ρ.1.1.1.1.2 → ρ.1.2
        (ρ.1.1.1.1.2 * ρ.2) = ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)) (fun ρ =>
        Gal((field u.d).K/ℚ)) q9 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gal((field u.d).K/ℚ)) q9 Transfer.Prog.empty q27) u.h.I) u.d.S) q26) σ)) (fun i σ => IsInertia v (q29 i) → q23 (q28.run i) (q29 i * σ) = q23 (q28.run i) σ) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q8 _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ _ _))) q42 :) :); have q45 := (@Transfer.tr_std q22.stage StationField (field u.d) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q8 _ (fun i => field u.d) (@Transfer.Prog.models_empty q22.stage) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q46 :); have q48 := (Transfer.tr_all q9 _ (fun g =>
        ∀ (σ : Obj.El q9), Transfer.Prog.readProp ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K)) × Gal((field u.d).K/ℚ)) (fun ρ =>
        IsInertia v ρ.1.1.1.1.2 → ρ.1.2 (ρ.1.1.1.1.2 * ρ.2) = ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) × (Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2)
        (field u.d).K)) (fun ρ => Gal((field u.d).K/ℚ)) q9 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) × Type) (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Gal((field u.d).K/ℚ)) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gal((field u.d).K/ℚ)) q9 Transfer.Prog.empty g) u.h.I) u.d.S) q26) σ)) (fun i g => ∀ (σ : Gal((field u.d).K/ℚ)), IsInertia v g → q23 i (g * σ) = q23 i σ) q47 q44 :); have q103 := (fun (q49 : Reidx q22.stage)
        (q50 : ∀ (i : ShelfModel.Sample) (g σ : Gal((field u.d).K/ℚ)), IsInertia v g → q23 (q49.run i) (g * σ) = q23 (q49.run i) σ) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q22.run (q49.run i)))
        (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q3 q22) q49) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q22.run (q49.run i))) q93 (Rep.reidx (Rep.reidx q6 q22) q49) :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) q25 _ q26 _ (fun i => q23 (q49.run i)) q94 (Rep.reidx q24 q49) :);
        have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ q95 :); have q97 := (@Transfer.Prog.models_push q49.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FinEmb
        (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field u.d).K) (Params.localMat q7 (std p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty u.h.I) u.d.S) (focus u v q26) (fun i => ⟨⟨PUnit.unit, q2 (q22.run (q49.run i))⟩, q5 (q22.run (q49.run i))⟩) (fun i w => if w = v then q23 (q49.run i) else 0) q94 q96 :);
        have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (w : FinEmb (field u.d).K p) (g : Gal((field u.d).K/ℚ)) (σ : Gal((field u.d).K/ℚ)), IsInertia w g → ρ.2 w (g * σ) = ρ.2 w σ) _ _ q97 :); have q101 := (fun
        (q100 : ShelfModel.Sample) => q0 _ _ _ (q50 q100) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q99 q101) :) :); (Transfer.dischargeProof _ _ _ a _ q48 q103 :) :); (Transfer.discharge _ _ q25 _ _ q21 q104 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q107 :)
      exact Transfer.doneClose _ _ q109); clear a; intro capture capture capture a)
  intro w g σ i
  dsimp only
  split
  · subst w; exact a g σ i
  · rfl

theorem clear (p : Nat.Primes) {A : u.d.Bop} (h : A.Rat) :
    ∃ d, 0 ≤ d ∧ ∀ v : FinEmb u.d.K p, (u.d.lift (u.d.pow p d) * A).IntegralAt v := by
  choose d nd k using fun σ => (h σ).exists_integralAt p
  obtain ⟨e,b⟩ := (Set.finite_range d).bddAbove
  refine ⟨e,(nd 1).trans (b (Set.mem_range_self 1)), fun v σ => ?_⟩
  have le : 0 ≤ e - d σ := sub_nonneg.mpr (b (Set.mem_range_self σ))
  change (Op.qpow u.d.n p e * A σ).IntegralAt _
  rw [←sub_add_cancel e (d σ), Op.qpow_add, mul_assoc]
  exact ((Op.good_qpow _ p le).integral.integralAt _).mul (k σ _)

set_option maxHeartbeats 4000000 in
theorem factor (v : FinEmb u.d.K p) {A : u.d.Bop} (h : A.Rat) (d : ℝ) :
    u.params.atPrime (std p) (u.sendB (u.d.lift (u.d.pow p d) * A)) * u.focus v 1 =
    u.params.atPrime (std p) (u.sendB (u.d.lift (u.d.pow p d))) * u.part v A := by
  rw [u.sendB_mul _ (fun σ => (h σ).supp)]
  · unfold part
    have f := u.params.finite
    (suffices q0 : ∀ (capture : Type), ∀ (x9 : Type), (Finite (capture × x9)) → ∀ (x11 : Finite (capture × x9)), ∀ (x12 : (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
       ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K), ∀ (x13 : (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K), @Eq ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@HMul.hMul ((@FinEmb ((field u.d).K)
       ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) ((@FinEmb
       ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9)
       (capture × x9) (field u.d).K) ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
       ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@instHMul ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@Pi.instMul (@FinEmb ((field u.d).K) ((field u.d).field) p) (fun (x14 : @FinEmb ((field u.d).K)
       ((field u.d).field) p) => (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (fun
       (i : @FinEmb ((field u.d).K) ((field u.d).field) p) => @Pi.instMul (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
       ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
       ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix
       (capture × x9) (capture × x9) (field u.d).K) (fun (x15 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) =>
       @Matrix.instMulOfFintypeOfAddCommMonoid (capture × x9) ((field u.d).K) (@Fintype.ofFinite (capture × x9) (@NF.instMulElArrMatOfHFinite_1._proof_1 (@Sigma.mk
       ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
       ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
       ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
       (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@FinEmb ((field u.d).K)
       ((field u.d).field) p)) (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)))) (capture × x9)) (field u.d)) x11) (fun (x16 : @FinEmb
       ((field u.d).K) ((field u.d).field) p) => @HMul.hMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9)
       (capture × x9) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) ((@AlgEquiv ℚ
       ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@instHMul ((@AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@Pi.instMul (@AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x9) (capture × x9) (field u.d).K) (fun (x17 : @AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid (capture × x9) ((field u.d).K) (@Fintype.ofFinite (capture × x9)
       (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
       ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk
       ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1})
       (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)))) (capture × x9)) (field u.d)) x11) x12) x13))) (@Distrib.toMul
       ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
       (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))) x12 x13)) (fun (w : FinEmb
       (field u.d).K p) => @ite ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ _ _ (@DivisionRing.toRatAlgebra ((field u.d).K) _ (focus._proof_2 u)) (@DivisionRing.toRatAlgebra ((field u.d).K) _ (focus._proof_2 u))) → Matrix (capture × x9)
       (capture × x9) (field u.d).K) (w = v) _ (@OfNat.ofNat ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9)
       (capture × x9) (field u.d).K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9)
       (capture × x9) (field u.d).K) (@Pi.instOne (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x9)
       (capture × x9) (field u.d).K) (fun (x17 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.one (capture × x9)
       ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) 0)))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))))) (fun (x16 : @FinEmb ((field u.d).K) ((field u.d).field) p) => @HMul.hMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
       ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra
       ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
       ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@instHMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@Pi.instMul (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x9) (capture × x9) (field u.d).K) (fun (x17 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid (capture × x9) ((field u.d).K) (@Fintype.ofFinite (capture × x9) (@NF.instMulElArrMatOfHFinite._proof_1
       (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
       ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
       (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
       ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra
       ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)))) (capture × x9)) (field u.d)) x11) x12) x13))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K)
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))) x12 x13) (fun (w : FinEmb (field u.d).K p) => @ite ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ _ _
       (@DivisionRing.toRatAlgebra ((field u.d).K) _ (focus._proof_2 u)) (@DivisionRing.toRatAlgebra ((field u.d).K) _ (focus._proof_2 u))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (w = v) _ (@OfNat.ofNat ((@AlgEquiv ℚ
       ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@Pi.instOne (@AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x9) (capture × x9) (field u.d).K) (fun (x17 : @AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.one (capture × x9) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero
       ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))))
       ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) 0)) (@HMul.hMul ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
       ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
       ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra
       ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K)
       ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
       (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@instHMul ((@FinEmb ((field u.d).K)
       ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (@Pi.instMul
       (@FinEmb ((field u.d).K) ((field u.d).field) p) (fun (x14 : @FinEmb ((field u.d).K) ((field u.d).field) p) => (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
       ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
       ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x9) (capture × x9) (field u.d).K) (fun (i : @FinEmb ((field u.d).K) ((field u.d).field) p) => @Pi.instMul (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x9) (capture × x9) (field u.d).K) (fun (x15 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
       ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
       (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K)
       ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid (capture × x9) ((field u.d).K) (@Fintype.ofFinite (capture × x9) (@NF.instMulElArrMatOfHFinite_1._proof_1
       (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
       ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
       ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
       (fun ρ => StationField) (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@FinEmb ((field u.d).K)
       ((field u.d).field) p)) (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
       (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
       (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)))) (capture × x9)) (field u.d)) x11) (fun x => x12)) (fun w =>
       if w = v then x13 else 0)))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
       ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))))
       (fun x => x12) (fun w => if w = v then x13 else 0)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q7 := params u
        let q8 := q7.L
        let q9 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
        have q15 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx u.h.I u.h.idx) (@instHFiniteOfHIdx u.d.S u.d.idx)
        let q21 := q7.k
        let q22 := NF.Gal q21
        let q23 := field u.d
        have q24 := NF.Gal._proof_1 (⟨PUnit.unit, q23⟩)
        let q25 := fun (i : ShelfModel.Sample) => Gal(q23.K/ℚ)
        let q32 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField
        let q33 := fixed StationField
        let q34 := fun (i : ShelfModel.Sample) => q23
        let q37 := Params.mat q7
        let q43 := Params.branch q7
        let q44 := sendB u (DFunLike.coe (Script.lift u.d) (Script.pow u.d p d))
        let q59 := sendB u A
        let q60 := NF.fin q21 (std p)
        let q61 := q44 * q59
        let q62 := Params.atPrime q7 (std p) q61
        have q63 := @NF.instMulElArrMatOfHFinite_1._proof_2 q21 q60 q22 _ q15 q62 (focus u v 1)
        let q78 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) => StationField
        have q81 := @NF.instMulElArrMatOfHFinite._proof_2 q21 q22 _ q15 q44 q59
        let q86 := fun (ρ : { ρ : Sigma q32 // Finite ρ.1.2 }) => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K
        let q87 := Arr q22 (NF.mat q21 q8 q8)
        let q90 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K
        let q100 := fun (ρ : { ρ : Sigma q78 // Finite ρ.1.2 }) => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K
        let q101 := Arr q60 q87
        let q108 := fun (i : ShelfModel.Sample) => Gal(q23.K/ℚ)
        let q117 := fun (ρ : (_ : (_ : Unit) × Type) × Type) => StationField
        let q119 := fun (ρ : Sigma q117) => Matrix ρ.fst.fst.snd ρ.fst.snd ρ.snd.K
        let q121 := fun (ρ : (_ : (_ : Unit) × Type) × Type) => ρ.fst.snd → ρ.snd
        let q125 := fun (ρ : (_ : (_ : Unit) × Type) × Type) => Gal(q23.K/ℚ) → Matrix (ρ.fst.snd × ρ.snd) (ρ.fst.snd × ρ.snd) q23.K
        let q127 := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => FinEmb ρ.fst.snd.K ρ.snd
        let q139 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Gal(q23.K/ℚ) → Matrix (ρ.fst.snd × ρ.snd) (ρ.fst.snd × ρ.snd) q23.K
        let q140 := fun (ρ : Sigma q139) => FinEmb q23.K p → Gal(q23.K/ℚ) → Matrix (ρ.fst.fst.snd × ρ.fst.snd) (ρ.fst.fst.snd × ρ.fst.snd) q23.K
        have q148 := fun (q103 : ShelfModel.Stage) => have q109 := (Transfer.Prog.models_push _ (fun ρ => StationField) q33 _ (std q23) _ q34 (@Transfer.Prog.models_empty q103) (@Transfer.tr_std q103 StationField q23) :);
          have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q108 (@Transfer.Prog.models_empty q103) q110 :); have q146 := (fun
          (q104 : ShelfModel.Sample → Type) (q105 : Rep q103 u.h.I q104) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q104 (@Transfer.Prog.models_empty q103) q105 :); have q144 := (fun
          (q106 : ShelfModel.Sample → Type) (q107 : Rep q103 u.d.S q106) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q106 q112 q107 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.fst.snd × ρ.snd) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q104 i × q106 i) (@Transfer.Prog.models_empty q103) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q8 _ (fun i => q104 i × q106 i) q115 q114 :); have q118 := (Transfer.Prog.models_push _ q117 q33 _ q21 _ q34 q116 (@Transfer.tr_std q103 StationField q23) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q37 _ (fun i => Matrix (q104 i × q106 i) (q104 i × q106 i) q23.K) q111 (Transfer.Prog.rep_readType _ q119 _ _ q118) :); have q142 := (fun (q122 : Reidx q103) (q123 : (i : ShelfModel.Sample) → Gal(q23.K/ℚ) → Matrix (q104
          (q122.run i) × q106 (q122.run i)) (q104 (q122.run i) × q106 (q122.run i)) q23.K) (q124 : @Rep q122.stage q43 (fun i => Gal(q23.K/ℚ) → Matrix (q104 (q122.run i) × q106 (q122.run i)) (q104 (q122.run i) × q106
          (q122.run i)) q23.K) 1 q123) => have q126 := (Transfer.Prog.models_push _ q125 q43 _ 1 _ q123 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ Unit _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q103 q4 _ _ q104 q105 q122)) (@Rep.reidx q103 q4 _ _ q106 q107 q122)) q124 :); have q128 := (Transfer.Prog.rep_readType _ q127 _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
          (@Transfer.Prog.models_push _ Unit _ q33 _ q21 _ q34 (@Transfer.Prog.models_empty q122.stage) (@Transfer.tr_std _ _ q23)) (@Transfer.tr_std _ _ p)) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q60 _ (fun i =>
          FinEmb q23.K p) (@Transfer.Prog.models_empty q122.stage) q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => StationField) q33 _ q21 _ q34 (@Transfer.Prog.models_empty q122.stage)
          (@Transfer.tr_std q122.stage StationField q23) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q108
          (@Transfer.Prog.models_empty q122.stage) q131 :); have q133 := (Transfer.Prog.rep_readType _ q9 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
          (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx q103 q4 _ _ q104 q105 q122)) (@Rep.reidx q103 q4 _ _ q106 q107 q122)) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q104 (q122.run i) × q106
          (q122.run i)) (@Transfer.Prog.models_empty q122.stage) q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q104 (q122.run i) × q106 (q122.run i)) q134 q133 :);
          have q136 := (Transfer.Prog.models_push _ q117 q33 _ q21 _ q34 q135 (@Transfer.tr_std q122.stage StationField q23) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Matrix (q104 (q122.run i) × q106
          (q122.run i)) (q104 (q122.run i) × q106 (q122.run i)) q23.K) q132 (Transfer.Prog.rep_readType _ q119 _ _ q136) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => Gal(q23.K/ℚ) → Matrix (q104
          (q122.run i) × q106 (q122.run i)) (q104 (q122.run i) × q106 (q122.run i)) q23.K) q129 (Transfer.Prog.rep_readType _ q121 _ _ q137) :); have q141 := (Transfer.Prog.fits _ q140 (fun ρ w => if w = v then ρ.snd else 0) _
          (Params.localMat q7 (std p)) _ q126 (Transfer.Prog.rep_readType _ q121 _ _ q138) :); (Transfer.doneBase q122.stage _ q141 :) :); (Transfer.discharge _ _ q43 _ _ (Transfer.Prog.rep_readType _ q121 _ _ q120) q142 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q146 :)
        have q150 := @NumberField.to_charZero _ _ (Script.numberField u.d)
        let q155 := fun (ρ : Sigma q100) => ρ.1.1.1.1.1.2 → ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K
        let q157 := Params.atPrime q7 (std p) q44
        have q158 := @NF.instMulElArrMatOfHFinite_1._proof_2 q21 q60 q22 _ q15 q157 (focus u v q59)
        have q198 := fun (q161 : ShelfModel.Stage) => have q166 := (Transfer.Prog.models_push _ (fun ρ => StationField) q33 _ (std q23) _ q34 (@Transfer.Prog.models_empty q161) (@Transfer.tr_std q161 StationField q23) :);
          have q167 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q108 (@Transfer.Prog.models_empty q161) q167 :); have q196 := (fun
          (q162 : ShelfModel.Sample → Type) (q163 : Rep q161 u.h.I q162) => have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ q162 (@Transfer.Prog.models_empty q161) q163 :); have q194 := (fun
          (q164 : ShelfModel.Sample → Type) (q165 : Rep q161 u.d.S q164) => have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q164 q169 q165 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.fst.snd × ρ.snd) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q162 i × q164 i) (@Transfer.Prog.models_empty q161) q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q8 _ (fun i => q162 i × q164 i) q172 q171 :); have q174 := (Transfer.Prog.models_push _ q117 q33 _ q21 _ q34 q173 (@Transfer.tr_std q161 StationField q23) :); have q175 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q37 _ (fun i => Matrix (q162 i × q164 i) (q162 i × q164 i) q23.K) q168 (Transfer.Prog.rep_readType _ q119 _ _ q174) :); have q192 := (fun (q176 : Reidx q161) (q177 : (i : ShelfModel.Sample) → Gal(q23.K/ℚ) → Matrix (q162
          (q176.run i) × q164 (q176.run i)) (q162 (q176.run i) × q164 (q176.run i)) q23.K) (q178 : Rep q176.stage q59 q177) => have q179 := (Transfer.Prog.models_push _ q125 q43 _ q59 _ q177 (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
          (@Transfer.Prog.models_push _ Unit _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q161 q4 _ _ q162 q163 q176)) (@Rep.reidx q161 q4 _ _ q164 q165 q176)) q178 :); have q180 := (Transfer.Prog.rep_readType _ q127 _ _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ Unit _ q33 _ q21 _ q34 (@Transfer.Prog.models_empty q176.stage) (@Transfer.tr_std _ _ q23)) (@Transfer.tr_std _ _ p)) :);
          have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q60 _ (fun i => FinEmb q23.K p) (@Transfer.Prog.models_empty q176.stage) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => StationField) q33 _ q21 _ q34
          (@Transfer.Prog.models_empty q176.stage) (@Transfer.tr_std q176.stage StationField q23) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q22 _ q108 (@Transfer.Prog.models_empty q176.stage) q183 :); have q185 := (Transfer.Prog.rep_readType _ q9 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
          (@Transfer.Prog.models_empty q176.stage) (@Rep.reidx q161 q4 _ _ q162 q163 q176)) (@Rep.reidx q161 q4 _ _ q164 q165 q176)) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q162 (q176.run i) × q164
          (q176.run i)) (@Transfer.Prog.models_empty q176.stage) q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q162 (q176.run i) × q164 (q176.run i)) q186 q185 :);
          have q188 := (Transfer.Prog.models_push _ q117 q33 _ q21 _ q34 q187 (@Transfer.tr_std q176.stage StationField q23) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Matrix (q162 (q176.run i) × q164
          (q176.run i)) (q162 (q176.run i) × q164 (q176.run i)) q23.K) q184 (Transfer.Prog.rep_readType _ q119 _ _ q188) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => Gal(q23.K/ℚ) → Matrix (q162
          (q176.run i) × q164 (q176.run i)) (q162 (q176.run i) × q164 (q176.run i)) q23.K) q181 (Transfer.Prog.rep_readType _ q121 _ _ q189) :); have q191 := (Transfer.Prog.fits _ q140 (fun ρ w => if w = v then ρ.snd else 0) _
          (Params.localMat q7 (std p)) _ q179 (Transfer.Prog.rep_readType _ q121 _ _ q190) :); (Transfer.doneBase q176.stage _ q191 :) :); (Transfer.discharge _ _ q43 _ _ (Transfer.Prog.rep_readType _ q121 _ _ q175) q192 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q161 (Type 1) Type) q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q161 (Type 1) Type) q196 :)
        have q206 := @NumberField.to_charZero _ _ (Script.numberField u.d)
        have q217 := fun (q1 : ShelfModel.Stage) => have q215 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 u.h.I q2) => have q213 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 u.d.S q5) =>
          have q10 := (Transfer.Prog.rep_readType _ q9 _ _ (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q6) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q11 :); have q211 := (fun
          (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Finite (q2 (q13.run i) × q5 (q13.run i))) => have q16 := (Transfer.Prog.rep_readType _ q9 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q13)) (@Rep.reidx q1 q4 _ _ q5 q6 q13)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ (fun i => q2
          (q13.run i) × q5 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q17 :);
          have q209 : (∀ (q19 : Reidx q13.stage), (∀ (i : ShelfModel.Sample), Finite (q2 (q13.run (q19.run i)) × q5 (q13.run (q19.run i)))) → @Transfer.Need q19.stage ShelfModel.Stage.first (@Eq (Obj.El (Arr q60 (Arr q22 (NF.mat q21
            (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S))))) (@Transfer.Prog.read (Sigma q155) (fun ρ => ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (ρ : Sigma q155) => @HMul.hMul
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a =>
            ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) => @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x96 : ρ.1.1.1.1.1.2) =>
            @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2 (NF.instMulElArrMatOfHFinite_1._proof_1 ρ)) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q100) q155 (Arr q60 (Arr q22 (NF.mat q21
            (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.assumeProof (Sigma q78) (fun
            (ρ : Sigma q78) => Finite ρ.1.2) (HFinite (ProdObj u.h.I u.d.S)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) q4 Transfer.Prog.empty q60) q22) (ProdObj u.h.I u.d.S)) q21) q15) q62) (focus u v (OfNat.ofNat (nat_lit 1)))) (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) q63) (@Transfer.Prog.read
            (Sigma q155) (fun ρ => ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (ρ : Sigma q155) => @HMul.hMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a => ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) =>
            @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x96 : ρ.1.1.1.1.1.2) => @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2
            (NF.instMulElArrMatOfHFinite_1._proof_1 ρ)) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q100) q155 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S))))
            (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.assumeProof (Sigma q78) (fun (ρ : Sigma q78) => Finite ρ.1.2) (HFinite
            (ProdObj u.h.I u.d.S)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q60) q22) (ProdObj u.h.I u.d.S)) q21) q15) q157)
            (focus u v q59)) (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) q158))) := (fun (q19 : Reidx q13.stage) (q20 : ∀ (i : ShelfModel.Sample), Finite (q2 (q13.run (q19.run i)) × q5 (q13.run
          (q19.run i)))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q25 (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std _ _ _))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
          (Rep.reidx q3 q13) q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ (fun i => q5 (q13.run (q19.run i))) q27 (Rep.reidx (Rep.reidx q6 q13) q19) :); let q29 := (fun i => q2 (q13.run (q19.run i)) × q5
          (q13.run (q19.run i)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q29 (@Transfer.Prog.models_empty q19.stage) (Transfer.Prog.rep_readType _ q9 _ _ q28) :); have q31 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q8 _ q29 q30 (Transfer.Prog.rep_readType _ q9 _ _ q28) :); have q35 := (Transfer.Prog.models_push _ q32 q33 _ q21 _ q34 q31 (@Transfer.tr_std q19.stage StationField q23) :);
          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Matrix (q2 (q13.run (q19.run i)) × q5 (q13.run (q19.run i)))
          (q2 (q13.run (q19.run i)) × q5 (q13.run (q19.run i))) q23.K) q26 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :);
          have q208 : (∀ (q40 : Reidx q19.stage), ∀ (q41 : (i : ShelfModel.Sample) → Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run i))) × q5 (q13.run (q19.run (q40.run i)))) (q2 (q13.run (q19.run (q40.run i))) × q5 (q13.run (q19.run
            (q40.run i)))) q23.K), (Rep q40.stage q44 q41) → @Transfer.Need q40.stage ShelfModel.Stage.first (@Eq (Obj.El (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S))))) (@Transfer.Prog.read (Sigma q155)
            (fun ρ => ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (ρ : Sigma q155) => @HMul.hMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a => ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) =>
            @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x96 : ρ.1.1.1.1.1.2) => @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2
            (NF.instMulElArrMatOfHFinite_1._proof_1 ρ)) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q100) q155 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S))))
            (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.assumeProof (Sigma q78) (fun (ρ : Sigma q78) => Finite ρ.1.2) (HFinite
            (ProdObj u.h.I u.d.S)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q60) q22) (ProdObj u.h.I u.d.S)) q21) q15) q62)
            (focus u v (OfNat.ofNat (nat_lit 1)))) (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) q63) (@Transfer.Prog.read (Sigma q155) (fun ρ =>
            ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (ρ : Sigma q155) => @HMul.hMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a => ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) =>
            @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x96 : ρ.1.1.1.1.1.2) => @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2
            (NF.instMulElArrMatOfHFinite_1._proof_1 ρ)) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q100) q155 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S))))
            (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.assumeProof (Sigma q78) (fun (ρ : Sigma q78) => Finite ρ.1.2) (HFinite
            (ProdObj u.h.I u.d.S)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q60) q22) (ProdObj u.h.I u.d.S)) q21) q15) q157)
            (focus u v q59)) (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) q158))) := (fun (q40 : Reidx q19.stage) (q41 : (i : ShelfModel.Sample) → Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run
          (q40.run i))) × q5 (q13.run (q19.run (q40.run i)))) (q2 (q13.run (q19.run (q40.run i))) × q5 (q13.run (q19.run (q40.run i)))) q23.K) (q42 : Rep q40.stage q44 q41) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q33 _ q21 _ q34 (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage StationField q23) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q25 (@Transfer.Prog.models_empty q40.stage) q46 :); have q48 := (Transfer.Prog.rep_readType _ q9 _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q13) q19) q40)) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q6 q13) q19) q40)) :);
          let q49 := (fun i => q2 (q13.run (q19.run (q40.run i))) × q5 (q13.run (q19.run (q40.run i))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q49 (@Transfer.Prog.models_empty q40.stage) q48 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q49 q50 q48 :); have q52 := (Transfer.Prog.models_push _ q32 q33 _ q21 _ q34 q51 (@Transfer.tr_std q40.stage StationField q23) :);
          have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Matrix (q2 (q13.run (q19.run (q40.run i))) × q5 (q13.run
          (q19.run (q40.run i)))) (q2 (q13.run (q19.run (q40.run i))) × q5 (q13.run (q19.run (q40.run i)))) q23.K) q47 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :);
          have q207 : (∀ (q56 : Reidx q40.stage), ∀ (q57 : (i : ShelfModel.Sample) → Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run
            (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K), (Rep q56.stage q59 q57) → @Transfer.Need q56.stage ShelfModel.Stage.first (@Eq (Obj.El (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S)
            (ProdObj u.h.I u.d.S))))) (@Transfer.Prog.read (Sigma q155) (fun ρ => ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (ρ : Sigma q155) => @HMul.hMul
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a =>
            ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) => @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x96 : ρ.1.1.1.1.1.2) =>
            @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2 (NF.instMulElArrMatOfHFinite_1._proof_1 ρ)) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q100) q155 (Arr q60 (Arr q22 (NF.mat q21
            (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.assumeProof (Sigma q78) (fun
            (ρ : Sigma q78) => Finite ρ.1.2) (HFinite (ProdObj u.h.I u.d.S)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
            Type) q4 Transfer.Prog.empty q60) q22) (ProdObj u.h.I u.d.S)) q21) q15) q62) (focus u v (OfNat.ofNat (nat_lit 1)))) (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) q63) (@Transfer.Prog.read
            (Sigma q155) (fun ρ => ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (ρ : Sigma q155) => @HMul.hMul (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K)
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@instHMul
            (ρ.1.1.1.1.1.1.2 → ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (@Pi.instMul ρ.1.1.1.1.1.1.2 (fun a => ρ.1.1.1.1.1.2 → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (i : ρ.1.1.1.1.1.1.2) =>
            @Pi.instMul ρ.1.1.1.1.1.2 (fun a => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2.K) (fun (x96 : ρ.1.1.1.1.1.2) => @Matrix.instMulOfFintypeOfAddCommMonoid ρ.1.1.1.1.2 ρ.1.1.1.2.K (@Fintype.ofFinite ρ.1.1.1.1.2
            (NF.instMulElArrMatOfHFinite_1._proof_1 ρ)) _ _)))) ρ.1.2 ρ.2) (Transfer.Prog.push (Sigma q100) q155 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S))))
            (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) (Transfer.Prog.assumeProof (Sigma q78) (fun (ρ : Sigma q78) => Finite ρ.1.2) (HFinite
            (ProdObj u.h.I u.d.S)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4
            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q60) q22) (ProdObj u.h.I u.d.S)) q21) q15) q157)
            (focus u v q59)) (Arr q60 (Arr q22 (NF.mat q21 (ProdObj u.h.I u.d.S) (ProdObj u.h.I u.d.S)))) q158))) := (fun (q56 : Reidx q40.stage) (q57 : (i : ShelfModel.Sample) → Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run
          (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (q58 : Rep q56.stage q59 q57) => have q65 := (fun
          (q64 : ShelfModel.Sample) => q20 (q40.run (q56.run q64)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q33 _ q21 _ q34 (@Transfer.Prog.models_empty q56.stage)
          (@Transfer.tr_std q56.stage StationField q23) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q66 (@Transfer.tr_std q56.stage Nat.Primes p) :);
          have q68 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q60 _ (fun i => FinEmb q23.K p) (@Transfer.Prog.models_empty q56.stage) q68 :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q25 q69 (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q13) q19) q40) q56 :); let q72 := (fun i => q5
          (q13.run (q19.run (q40.run (q56.run i)))) :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q19) q40) q56 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q19.run
          (q40.run (q56.run i))))) (@Transfer.Prog.models_empty q56.stage) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q72 q74 q71 :); let q76 := (fun i => q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5
          (q13.run (q19.run (q40.run (q56.run i)))) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q76 q70 (Transfer.Prog.rep_readType _ q9 _ _ q75) :);
          have q79 := (Transfer.Prog.models_push _ q78 q33 _ q21 _ q34 q77 (@Transfer.tr_std q56.stage StationField q23) :); have q80 := (@Transfer.Prog.models_assumeProof q56.stage (Sigma q78) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q60) q22) q8) q21) q15 (fun i => ⟨⟨⟨⟨PUnit.unit, FinEmb q23.K p⟩, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))⟩, q23⟩) q65 q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ q25 (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8 _ q76 q82 (Transfer.Prog.rep_readType _ q9 _ _ q75) :); have q84 := (Transfer.Prog.models_push _ q32 q33 _ q21 _ q34 q83
          (@Transfer.tr_std q56.stage StationField q23) :); have q85 := (@Transfer.Prog.models_assumeProof q56.stage (Sigma q32) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q32 q33 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q22) q8) q21) q15 (fun i => ⟨⟨⟨PUnit.unit, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run
          (q19.run (q40.run (q56.run i))))⟩, q23⟩) q65 q84 :); have q88 := (Transfer.Prog.models_push _ q86 q87 _ q44 _ (fun i => q41 (q56.run i)) q85 (@Rep.reidx _ q43 _ q44 q41 q42 q56) :); have q89 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q87 _ q59 _ q57 q88 q58 :); have q94 := (fun (q91 : ShelfModel.Sample) => have q92 := (q20 (q40.run (q56.run q91)) :); (NF.instMulElArrMatOfHFinite._proof_1
          (⟨⟨⟨⟨⟨⟨PUnit.unit, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run q91)))) × q5 (q13.run (q19.run (q40.run (q56.run q91))))⟩, q23⟩, q92⟩, q41 (q56.run q91)⟩, q57 q91⟩) :) :); have q95 := (Transfer.Prog.models_push _
          (fun ρ => StationField) q33 _ q7.k _ q34 (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage StationField q23) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q95
          (@Transfer.tr_std q56.stage Nat.Primes p) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7.L _ q76 q96 (Transfer.Prog.rep_readType _ q9 _ _ q75) :); have q98 := (Transfer.Prog.models_push _ q90 q43 _ q61 _ (fun
          (i : ShelfModel.Sample) => @HMul.hMul (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))) q23.K) (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K) (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K) (@instHMul (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K) (@Pi.instMul (Gal(q23.K/ℚ)) (fun a => Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))) q23.K) (fun (x100 : Gal(q23.K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K (Fintype.ofFinite (q2
          (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i)))))) _ _))) (q41 (q56.run i)) (q57 i)) q97 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q89) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
          (Params.atPrime._proof_1 q7 (std p) q61) _ q98 :); have q102 := (@Transfer.Prog.models_push q56.stage ({ ρ : Sigma q78 // Finite ρ.1.2 }) q100 q101 (Transfer.Prog.assumeProof (Sigma q78) (fun ρ => Finite ρ.1.2) (HFinite q8)
          (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q60) q22) q8) q21) q15) q62 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb q23.K p⟩, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))⟩, q23⟩, q20 (q40.run (q56.run i))⟩) (fun (i : ShelfModel.Sample) => fun (x107 : FinEmb q23.K p) => @HMul.hMul (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (@instHMul (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (@Pi.instMul (Gal(q23.K/ℚ)) (fun a => Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (fun (x108 : Gal(q23.K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q13.run (q19.run (q40.run
          (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K (Fintype.ofFinite (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i)))))) _ _))) (q41 (q56.run i)) (q57 i)) q80 q99 :);
          have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q21 q22 q8) _ q84 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.h.I _ (fun i => q2 (q13.run (q19.run (q40.run (q56.run i)))))
          (@Transfer.Prog.models_empty q56.stage) q73 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ u.d.S _ q72 q151 q71 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Gal(q23.K/ℚ) → Matrix (ρ.1.2 × ρ.2)
          (ρ.1.2 × ρ.2) q23.K) q43 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run
          (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (nat_lit 1) (@One.toOfNat1 (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run
          (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (@Pi.instOne (Gal(q23.K/ℚ)) (fun a => Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2
          (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (fun (x119 : Gal(q23.K/ℚ)) => @Matrix.one (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K (fun a b => propDecidable (a = b)) _ _)))) q152 q149 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _ q153 :); have q156 := (@Transfer.Prog.models_push q56.stage
          (Sigma q100) q155 q101 (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 q101 (Transfer.Prog.assumeProof (Sigma q78) (fun (ρ : Sigma q78) => Finite ρ.1.2) (HFinite q8) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
          (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q60) q22) q8) q21) q15) q62) (focus u v 1) (fun (i : ShelfModel.Sample) => @Sigma.mk
          ({ ρ : Sigma q78 // Finite ρ.1.2 }) q100 (⟨⟨⟨⟨⟨PUnit.unit, FinEmb q23.K p⟩, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))⟩, q23⟩, q20 (q40.run (q56.run i))⟩) (fun
          (x124 : FinEmb q23.K p) => @HMul.hMul (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))) q23.K) (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K) (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K) (@instHMul (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))) q23.K) (@Pi.instMul (Gal(q23.K/ℚ)) (fun a => Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))) q23.K) (fun (x125 : Gal(q23.K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K (Fintype.ofFinite (q2
          (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i)))))) _ _))) (q41 (q56.run i)) (q57 i))) (fun (i : ShelfModel.Sample) => fun (w : FinEmb q23.K p) => @ite (Gal(q23.K/ℚ) → Matrix (q2 (q13.run
          (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (w = v) _ (@OfNat.ofNat (Gal(q23.K/ℚ) → Matrix
          (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (nat_lit 1) (@One.toOfNat1
          (Gal(q23.K/ℚ) → Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K) (@Pi.instOne
          (Gal(q23.K/ℚ)) (fun a => Matrix (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K)
          (fun (x125 : Gal(q23.K/ℚ)) => @Matrix.one (q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run (q56.run i))))) q23.K (fun a b => propDecidable (a = b)) _ _)))) 0) q102 q154 :);
          have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.atPrime._proof_1 q7 (std p) q44) _ (@Transfer.Prog.models_push _ _ q90 q43 _ q44 _ _ q97 (@Rep.reidx _ q43 _ q44 q41 q42 q56)) :);
          have q160 := (@Transfer.Prog.models_push q56.stage ({ ρ : Sigma q78 // Finite ρ.1.2 }) q100 q101 (Transfer.Prog.assumeProof (Sigma q78) (fun ρ => Finite ρ.1.2) (HFinite q8) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q60) q22) q8) q21) q15) q157 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, FinEmb q23.K p⟩, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run
          (q40.run (q56.run i))))⟩, q23⟩, q20 (q40.run (q56.run i))⟩) (fun i x => q41 (q56.run i)) q80 q159 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q198) _
          (@Transfer.Prog.models_push _ _ _ q43 _ q59 _ q57 q152 q58) :); have q200 := (@Transfer.Prog.models_push q56.stage (Sigma q100) q155 q101 (Transfer.Prog.push { ρ : Sigma q78 // Finite ρ.1.2 } q100 q101 (Transfer.Prog.assumeProof
          (Sigma q78) (fun (ρ : Sigma q78) => Finite ρ.1.2) (HFinite q8) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) q78 q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Type) q4 Transfer.Prog.empty q60) q22) q8) q21) q15) q157) (focus u v q59) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, FinEmb q23.K p⟩, Gal(q23.K/ℚ)⟩, q2 (q13.run (q19.run (q40.run (q56.run i)))) × q5 (q13.run (q19.run (q40.run
          (q56.run i))))⟩, q23⟩, q20 (q40.run (q56.run i))⟩, fun x => q41 (q56.run i)⟩) (fun i w => if w = v then q57 i else 0) q160 q199 :); have q201 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q156)
          (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q200) :); have q204 := (fun (q202 : ShelfModel.Sample) => q0 _ _ (q14 (q19.run (q40.run (q56.run q202)))) (q20 (q40.run (q56.run q202))) (q41 (q56.run q202)) (q57 q202) :);
          (Transfer.doneBase q56.stage _ (Transfer.finish _ _ q201 q204) :) :); (Transfer.discharge _ _ q43 _ _ q55 q207 :) :); (Transfer.discharge _ _ q43 _ _ q39 q208 :) :); (Transfer.dischargeProof _ _ _ (id q15) _ (Transfer.tr_fact
          (IsHFinite q8) _ q18) q209 :) :); (Transfer.dischargeProof _ _ _ f _ (Transfer.tr_fact (IsHFinite q8) _ q12) q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q213 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q215 :)
        exact Transfer.doneClose _ _ q217); clear f; intro capture capture f capture capture capture)
    funext w σ
    by_cases e : w = v <;> simp [e]
  · exact fun _ => (Op.rat_qpow _ _ _).supp

end OAI.NumberTheory.ShaFiniteness.Init.Setup
