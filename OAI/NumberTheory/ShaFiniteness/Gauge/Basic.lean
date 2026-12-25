-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Op.Port
public import OAI.NumberTheory.ShaFiniteness.FS.Branch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth Pas

structure Gauge (D : Script) where
  theta : D.K
  unit : ∀ q (v : FinEmb D.K q), ‖v theta‖ = 1
  arch : ∀ v : Arch D.K, ‖v theta‖ ≤ Real.exp 1
  J : ℕˢ
  port : HP D.S (HFin J)
  fits : (J : ℝˢ) ≼ (D.n : ℝˢ)

namespace Gauge

variable {K : Type} [Field K]

def rows (h : K) (J r : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j ↦ h ^ (i.val + r*J) * (i.val + r*J).choose j.val

def inv (h : K) (J : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j ↦ (-1)^(i.val - j.val) * i.val.choose j.val * h⁻¹ ^ j.val

variable {D : Script} (g : Gauge D)

def h (σ : D.Br) : D.K := σ⁻¹ g.theta

def Gmat (J : ℕˢ) (x : Hy K) (r : ℕˢ) : Op (HFin J) K Gate :=
  Op.ofMatrix (Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × K) × ℕ) × ℕ) (fun ρ => Matrix (Fin (delta% (delta% ρ.1).2)) (Fin (delta% (delta% ρ.1).2)) K) (fun ρ => rows (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × K) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty x) J) r)
    (HMatrix (HFin J) (HFin J) K) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q19 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 J q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q4 q8 q5 :);
                     have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :);
                     have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q4 i)) q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q14 :); have q17 := (fun (q6 : ShelfModel.Sample → ℕ)
                     (q7 : Rep q1 r q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ q6 q9 q7 :); have q16 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2)
                     (Fin ρ.1.2) K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × K) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℕ) (fixed ℕ)
                     (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty x) J) r) (HMatrix (HFin J) (HFin J) K) (fun i => ⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩) q10 q15 :); (Transfer.doneBase q1 _ q16 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q21 :)
                   exact Transfer.doneClose _ _ q23)))

def Bmat (J : ℕˢ) (x : Hy K) : Op (HFin J) K Gate :=
  Op.ofMatrix (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × K) × ℕ) (fun ρ => Matrix (Fin (delta% ρ.2)) (Fin (delta% ρ.2)) K) (fun ρ => inv (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => K) (fixed K) Transfer.Prog.empty x) J) (HMatrix (HFin J) (HFin J) K) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → K) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ x _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q4 q6 q5 :);
                     have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                     have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ (HFin J) _ (fun i => Fin (q4 i)) q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q11 :); have q13 := (@Transfer.Prog.fits q1
                     ((_ : (_ : PUnit.{1}) × K) × ℕ) (fun ρ => Matrix (Fin ρ.2) (Fin ρ.2) K) (fun ρ => inv ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => K)
                     (fixed K) Transfer.Prog.empty x) J) (HMatrix (HFin J) (HFin J) K) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q12 :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                     (@Transfer.tr_std q1 Type ℕ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type K) q16 :)
                   exact Transfer.doneClose _ _ q18)))

/-- Gauge matrix, row block `r`. -/
def G (r : ℕ) : D.Bop := fun σ ↦
  Op.inflate g.port (Gmat g.J (std (g.h σ)) (std r))

/-- Inverse of the first block. -/
def B : D.Bop := fun σ ↦ Op.inflate g.port (Bmat g.J (std (g.h σ)))

def extra (r : ℕ) : D.Bop := g.G r * g.B

structure OK : Prop where
  Ggood (r : ℕ) : (g.G r).Good
  Gpure (r : ℕ) : (g.G r).Pure
  Bgood : g.B.Good
  Bpure : g.B.Pure
  extraGood (r : ℕ) : (g.extra r).Good
  extraPure (r : ℕ) : (g.extra r).Pure
  GB : g.G 0 * g.B = 1
  BG : g.B * g.G 0 = 1
  cost : (g.G 0).Costs (2 * sts ((g.J : ℝˢ) / D.n))

end Gauge
end OAI.NumberTheory.ShaFiniteness
