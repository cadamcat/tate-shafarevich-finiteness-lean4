-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Total
public import OAI.NumberTheory.EllipticRank.Low.Glaze
public import OAI.NumberTheory.EllipticRank.Low.Cross
public import OAI.NumberTheory.EllipticRank.Low.Envelope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

theorem Tune.span_sumOn {G L : Scale} {t : Tune G L} {P : NSA.Obj.{0}} {s : HFinset P}
    [G.Light s] [L.Light s] {F : P → G.R} {f : P → L.R}
    (hF : Legal F) (hf : Legal f) (e : ∀ p, t.Span (F p) (f p)) :
    t.Span (Scale.sumOn s F) (Scale.sumOn s f) := by
  have sub : ∀ i, i ∈ HFinset.pred s ↔ i ∈ s := fun _ => HFinset.mem_pred
  rw [← Scale.sum_subtype sub hF, ← Scale.sum_subtype sub hf, Span, div_eq_inv_mul,
      ← Scale.sum_mul _ (by exact fun I => plot_fun fun J r x a => Plot.app (hF J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
        ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred P) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty P) (HFinset.pred s)) J) ‹Plot x›)))]
  apply Tune.fix_sum (t := t) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto t.unit⁻¹ J)) (Plot.app (hF J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred P) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) (HFinset.pred s)) J) ‹Plot x›))))
  intro i
  rw [← div_eq_inv_mul]; exact e _

namespace Booth
variable (b : Booth) {a c : b.W}

def Bid (u : b.C.Zone a) (x : b.L.R) :=
  ∃ U, b.s.spool.Cheap U ∧ Screens U u ∧ b.t.Span (b.total U) x

def pct := b.L.res b.Q.δ.val

theorem fix_pct : b.t.Fix b.Q.δ b.pct := Scale.res_approx b.discount
theorem pct_nonneg : 0 ≤ b.pct := b.t.fix0.le b.fix_pct b.Q.δ_nonneg

theorem bid_nonneg {u : b.C.Zone a} {x} (k : b.Bid u x) : 0 ≤ x :=
  let ⟨_,_,_,s⟩ := k
  b.t.zero.le s (b.total_nonneg _)

theorem bid_prod {u : b.C.Zone a} {v : b.C.Zone c} {x y} (k : b.Bid u x) (h : b.Bid v y) :
    ∃ z, b.Bid (u.prod v) z ∧ z ≤ x+y := by
  obtain ⟨U,hU,e,s⟩ := k
  obtain ⟨V,hV,d,r⟩ := h
  have le := b.total_lag (U.prod V)
  rw [b.total_prod] at le
  have w := ((s.add r).fits.of_le (b.total_nonneg _) le).span
  exact ⟨_,⟨_,
    Spool.lag_prod (hA := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J) (hB := by exact fun I => plot_fun fun J r x a => legal_auto c J) (fun i : Probe.solo => i) (fun _ => a) (fun _ => c) hU hV (by 
                                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                                  have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                                  have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
                                                                                  let q3 := Probe.solo.obj
                                                                                  have q4 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q1 q2
                                                                                  have q5 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) q4 q2
                                                                                  have q6 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5
                                                                                  let q8 := Arr q3 q3
                                                                                  have q23 := fun (q7 : NSA.Obj.El q8) (q9 : Reidx ShelfModel.Stage.first) (q10 : ShelfModel.Sample → PUnit.{4} → PUnit.{4}) (q11 : Rep q9.stage q7 q10) =>
                                                                                    have q21 := (fun (q12 : NSA.Obj.El q3) (q13 : Reidx q9.stage) (q14 : ShelfModel.Sample → PUnit.{4}) (q15 : Rep q13.stage q12 q14) =>
                                                                                    have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q13.stage)
                                                                                    (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ q3 _
                                                                                    (fun i => PUnit.{4}) q16 (@Transfer.tr_std q13.stage (Type 3) (PUnit.{4})) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q8 _ q7 _
                                                                                    (fun i => q10 (q13.run i)) q17 (Rep.reidx q11 q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q3 _ q12 _ q14 q18 q15 :);
                                                                                    have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q3 q3 q7 q12) _ q19 :); (Transfer.tr_eq _ _ _ (ieval q7 q12) _ _ q15 q20 :) :);
                                                                                    (@Transfer.tr_all q9.stage q3 (fun i => PUnit.{4}) (fun i => i = ieval q7 i) (fun i i_1 => i_1 = q10 i i_1) (@Transfer.tr_std q9.stage (Type 3)
                                                                                       (PUnit.{4})) q21 :)
                                                                                  have q24 := Transfer.tr_ex q8 _ (fun g => ∀ (i : NSA.Obj.El q3), i = ieval g i) (fun i g => ∀ (i : PUnit.{4}), i = g i) q6 q23
                                                                                  have q26 := @AutoInt.solve (PUnit.{4}) (PUnit.{4}) (fun i => i)
                                                                                  have q27 := Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q26)
                                                                                  exact AutoInt.of_spec q27)),
    (e.prod d).lag (b.s.spool.prod hU.script hV.script), w⟩,
    w.le (s.add r) le⟩

theorem bid_grade {u : b.C.Zone a} {x} (f : b.reel.sig.Arr a c) (k : b.Bid u x) :
    ∃ y z, b.Bid (u.ker f) y ∧ b.Bid (u.image f) z ∧ y+z ≤ x ∧
    y+z+back b.bar u f ≤ (1+b.pct)*x := by
  obtain ⟨U,hU,e,s⟩ := k
  obtain ⟨i,j⟩ := hU.io f
  obtain ⟨h,g⟩ := b.total_grade U f
  have w : b.t.Span (b.voucher U f) (back b.bar u f) :=
    Tune.span_sumOn (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (b.D * Obj.Sub.dim (Film.montage (Film.image U f))) J)) (Plot.app (Plot.app (Obj.Sub.legal_dim J) (legal_auto (Hall.box
      (hot b) c) J)) (Plot.app (Plot.app (Film.legal_montage J) (legal_auto c J)) (Plot.app (Plot.app (Plot.app (Plot.app (Film.legal_image J) (legal_auto a J)) (legal_auto c J)) (Plot.app (Plot.app (Plot.app (legal_dye b J)
      (legal_auto a J)) ‹Plot x›) (legal_auto U J))) (legal_auto f J))))) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (b.d * Zone.dim (Zone.image u f)) J)) (Plot.app (Plot.app
      (Zone.legal_dim J) (legal_auto c J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto a J)) (legal_auto c J)) (Plot.app (Plot.app (Plot.app ((bar b).legal_red J) ‹Plot x›) (legal_auto a J)) (legal_auto u J)))
      (legal_auto f J))))
      fun p => (b.money.times (e.image f).dim).sub ((b.red_screen p e).image f).dim
  have le := add_le_add (b.total_lag (U.ker f)) (b.total_lag (U.image f))
  have le' := le.trans h
  have si := (s.fits.of_le (b.total_nonneg _)
    ((le_add_of_nonneg_left (b.total_nonneg _)).trans le')).span
  have sj := (s.fits.of_le (b.total_nonneg _)
    ((le_add_of_nonneg_right (b.total_nonneg _)).trans le')).span
  refine ⟨_,_,⟨_, j, (e.ker f).lag (b.s.spool.ker f hU.script), sj⟩,
    ⟨_, i, (e.image f).lag (b.s.spool.image f hU.script), si⟩,
    (sj.add si).le s le',?_⟩
  exact ((sj.add si).add w).le ((b.t.fix1.add b.fix_pct).times s)
    ((add_le_add le le_rfl).trans g)

end Booth
