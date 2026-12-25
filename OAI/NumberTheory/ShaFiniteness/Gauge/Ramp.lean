-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt
public import OAI.NumberTheory.ShaFiniteness.Fee.Defs
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth Pas
open OAI.NumberTheory.RankCircuits.Square (Stamp Slot)

/-- Stamps used in the budget. -/
def CoreStamp (s : Stamp) : Prop := s.a = s.t ∧ s.ell = 1/10

namespace Gauge
variable {D : Script}

structure Ramp (_ : Gauge D) where
  slot : Stamp
  N : ℕ
  [pos : NeZero N]
  thinner : Fin N → Option Stamp
  thin i s : thinner i = some s → s.Thin slot

attribute [instance] Ramp.pos

namespace Ramp
variable {g : Gauge D} (r : g.Ramp)

def order : ℕˢ := Slot.m (std r.slot) D.n

/-- Thinner order (the threshold) by column. -/
def l : HFin g.J ⟶ᵢ fixed ℕ :=
  @Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => fun (j : Fin (delta% (delta% ρ.1).2)) => @Option.elim Stamp ℕ (@thinner D g r (@bucketStd r.N (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @pos D g r)) (delta% (delta% ρ.1).2) j)) 0 (fun s => Stamp.m s (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% g.4)) (delta% D.6)) (Arr (HFin g.J) (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := @pos D g r
       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ (HFin g.J) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
         ℕ) q10 (@Transfer.tr_std q1 Type ℕ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q15 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 D.n q4) => have q7 := (Transfer.Prog.models_push _
         (fun ρ => ℕ) (fixed ℕ) _ D.n _ q4 q6 q5 :); have q14 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ j => Option.elim (r.thinner (bucketStd r.N ρ.1.2 j)) 0 fun s => Stamp.m s ρ.2)
         (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) D.n) (Arr (HFin g.J) (fixed ℕ)) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q12 :);
         (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
       exact Transfer.doneClose _ _ q19))

def slack (D : Script) : ℝ := (1 + rdLog D.K)⁻¹

lemma slack_pos (D : Script) : 0 < slack D := by
  rw [slack]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (rdLog_nonneg _))

lemma slack_le (D : Script) : slack D ≤ 1 := by
  rw [slack]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (rdLog_nonneg _))


structure Eligible : Prop where
  core : CoreStamp r.slot
  padding : 2 * r.order ≤ g.J
  dvd : std r.N ∣ g.J
  mono {j j'} : hval j ≤ hval j' → r.l j ≤ r.l j'
  edge {j} : g.J ≤ 2 * hval j → r.l j = r.order
  ramp {j j'} : hval j ≤ hval j' →
    (r.l j' : ℝˢ) - r.l j ≤ (hval j' : ℝˢ) - hval j + std (slack D) * r.order

open Classical in
def probe (h : g.OK) : Fee.Probe D where
  N := r.N
  block := icomp (bucket r.N g.J) (hpGet g.port)
  thinner := r.thinner
  A := g.G 0
  B := g.B
  extra := Finset.image g.extra (Finset.range (Module.finrank ℚ D.K + 1))
  okA σ := ⟨h.Ggood 0 σ, h.Gpure 0 σ⟩
  okB σ := ⟨h.Bgood σ, h.Bpure σ⟩
  okExtra x hx := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact fun σ ↦ ⟨h.extraGood i σ, h.extraPure i σ⟩
  inv₁ := h.BG
  inv₂ := h.GB

def fee (h : g.OK) : Fee D := ⟨r.slot, some (r.probe h)⟩

lemma valid_top (h : g.OK) : (r.fee h).Valid ⊤ where
  mem := Menu.mem_top _
  thinner hp := by
    cases hp
    exact fun i s he ↦ ⟨Menu.mem_top _, r.thin i s he⟩

end Ramp
end Gauge

structure Opening (C : ℝ) (D : Script) (fee : Fee D → ℝ) : Prop where
  ordinary {s} : CoreStamp s → fee (.ordinary s) ≤ C * s.t
  ramp (g : Gauge D) (h : g.OK) (r : g.Ramp) :
    r.Eligible → fee (r.fee h) ≤ C * sts ((g.J : ℝˢ) / D.n)

end OAI.NumberTheory.ShaFiniteness
