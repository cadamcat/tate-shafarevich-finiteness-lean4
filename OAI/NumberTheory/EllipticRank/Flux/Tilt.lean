-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Board
public import OAI.NumberTheory.EllipticRank.Flux.Layout
public import OAI.NumberTheory.EllipticRank.Flux.Tiny

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Menu
variable (d : Menu p)

theorem charge_tray (ci : hcard I = EjN 21) (x : d.Trial) :
    charge m ((d.tray I).cut x) =
      tier z 21 * (charge m x.1 + charge m x.2.1) + charge m x.2.2 := by
  simp only [tray,Mold.prod,Mold.pow,moldBin,MoldV,charge_prod,charge_pow,ci]
  rw [mul_add, ← add_assoc]; rfl

/-- From layout quote to invoice quote: can always reset bin cut to probe
  in unboosted cost, since charge increase is covered by eliminated travel. -/
private theorem quoted_tray (ci : hcard I = EjN 21)
    {N : (d.tray I).carrier.Sub} {v : z.G.R} (q : Solo (d.tray I) N v)
    {r s t c : z.G.R}
    (e : ∀ x, ((d.tray I).cut x).travel N = d.tariff r s t x + c) :
    d.Quoted p.base r s t (v - m.lip * c) where
  lower := by
    obtain ⟨⟨U,V,W⟩,h⟩ := q.lower
    rw [costOne,e,tariff,charge_tray d ci] at h
    dsimp only at h
    refine ⟨U,V,?_⟩
    rw [invoice,heat,← charge_probe]
    have g := charge_change (d.probe V) W
    rw [HX.Obj.Sub.travel_comm] at g
    linarith
  upper U V := by
    have h := q.upper ⟨U,V,d.probe V⟩
    rw [costOne,e,tariff,charge_tray d ci] at h
    dsimp only at h
    rw [HX.Obj.Sub.travel_self,d.charge_probe] at h
    unfold invoice heat
    linarith

/-- Apply Browsable choice against legal quote; sorted contenders give peaks. -/
theorem from_tray (ci : hcard I = EjN 21) (hb : Board p.pool (d.tray I))
    {T : NSA.Obj.{0}} (hi : HFinite T) (hc : hcard T ≤ tinyHorizon)
    (τ : T → z.G.R) (hτ : Legal τ) (ht : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    ∃ x : T → p.V.Sector, Legal x ∧ ∀ t, d.Peak (τ t) p.base (x t) := by
  have := testable_of_tiny hi hc
  obtain ⟨r,s,w,hs,hw,n,N,f,c,hN,hf,lc,e⟩ := d.layout ci τ hτ ht
  obtain ⟨v,hv,q⟩ := hb f hN hf
  let g t := v t - m.lip * c t
  have hg : Legal g := by unfold g; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hv J) ‹Plot x›)) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto m.lip J)) (Plot.app (lc J) ‹Plot x›))
  have qt (t) : d.Quoted p.base r (s t) (w t) (g t) := d.quoted_tray ci (q t) (e t)
  obtain ⟨y,hy,ach⟩ := ((Browsable.cut p.V).prod (Browsable.cut p.V)).choose (hl := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                                         (Plot.app (Plot.app (Plot.app (legal_invoice J_1) (legal_auto d J_1)) (legal_auto (base p) J_1)) (legal_auto r J_1)) (Plot.app (hs J_1) (Plot.app
                                                                                         (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (hw J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                                         (legal_ieval_const r_2 J_1) (plot_id J_1))))) (plot_fst ‹Plot x_1›)) (plot_snd ‹Plot x_1›))) (Plot.app (hg J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
    (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) hi hc
    (fun t a => d.invoice p.base r (s t) (w t) a.1 a.2 - g t)
    (fun t =>
      let ⟨U,V,h⟩ := (qt t).lower
      ⟨(U,V),by exact fun I => legal_auto (U, V) I,sub_nonpos.mpr h⟩)
    zero_lt_one
  exact ⟨fun t => sorted p.base (y t).1 (y t).2,by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_sorted J) (legal_auto (base p) J)) (plot_fst (Plot.app (hy J) ‹Plot x›))) (plot_snd (Plot.app (hy J) ‹Plot x›)),
    fun t => (qt t).peak (n t) p.base_rated (ht t).1 (ach t)⟩
