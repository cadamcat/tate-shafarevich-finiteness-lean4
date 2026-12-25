-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Stockroom
public import OAI.NumberTheory.EllipticRank.Low.Shards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

scoped instance : Sized a.b.cold a.b.t := a.b.pale.size
scoped instance : a.b.s.spool.Ready a.b.t := a.b.pale.ready

theorem hit_den : a.b.pale.Hit z.den (⊥ : a.sheets.C.Zone a.tinwire) := by
  have c := a.contained le_rfl a.den_le
  have e : a.b.pale.echo z.den (a := a.tinwire) = ⊥ :=
    Film.byFrame fun _ => (a.b.frame_white c _).trans a.d_eq.symm
  exact ⟨c,by rw [e]; exact Screens.bot⟩

abbrev high (x : ℝˢ) : Band a.b.pale.H (core a.tinwire) :=
  ⟨z.v x,z.den,z.den_le x⟩

abbrev lowBand (x : ℝˢ) : Band a.b.pale.L a.tinwire :=
  ⟨a.sheets.v x,⊥,bot_le⟩

theorem pale (x) : a.b.pale.Lit (a.high x) (a.lowBand x) :=
  ⟨a.hit_v x,a.hit_den⟩

abbrev gate (x) : Portal a.b.tune (z.V x) (a.sheets.V x) := (a.pale x).gate

section
variable {x y : ℝˢ} (F : z.V x ⟶ₕ z.V y)

theorem fresh_graph (k : a.swift a.grant F.graph.zone) :
    a.b.Fresh (w := a.pairwire) F.graph.zone :=
  ⟨((a.pale x).prod (a.pale y)).has F.graph,k⟩

def carry (k : a.swift a.grant F.graph.zone) : a.sheets.V x ⟶ₕ a.sheets.V y :=
  (a.pale x).restore (a.pale y) F _ (a.b.hit_ice (a.fresh_graph F k))

theorem maps_carry (k : a.swift a.grant F.graph.zone) :
    (a.gate x).Maps (a.gate y) F (a.carry F k) :=
  (a.pale x).maps_restore (a.pale y) F _ _

end

theorem legal_carry : Legal (@carry z r a) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Sheets.V z.toSheets (x i) ⟶ₕ Sheets.V z.toSheets
    (x_1 i)), Plot x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), swift a (grant a) (x_2 i).graph.zone), Plot x_3 → Plot fun i => carry a (x_2 i) (x_3 i) from fun I => plot_fun fun J r_1 x a_1 => plot_fun fun J_1 r_2 x_1 a_2 => plot_fun
    fun J_2 r_3 x_2 a_3 => plot_fun fun J_3 r_4 x_3 a_4 => h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex ‹Plot x_2› r_4) x_3 ‹Plot x_3›
  refine fun I x hx y hy F hF k hk => (?_ : Plot fun i => carry a (F i) (k i))
  change Plot (fun i => a.b.ice _ (a.fresh_graph (F i) (k i)))
  exact Plot.app
          (Plot.app
            (Plot.app (Booth.legal_ice (b a) I)
              (Plot.app (legal_wire I)
                (Plot.app (Plot.app (Obj.legal_prod I) (Plot.app (Sheets.legal_V (sheets a) I) hx))
                  (Plot.app (Sheets.legal_V (sheets a) I) hy))))
            (Plot.app
              (Plot.app (Sub.legal_zone I)
                (Plot.app (Plot.app (Obj.legal_prod I) (Plot.app (Sheets.legal_V z.toSheets I) hx))
                  (Plot.app (Sheets.legal_V z.toSheets I) hy)))
              (Plot.app
                (Plot.app (Plot.app (Hom.legal_graph I) (Plot.app (Sheets.legal_V z.toSheets I) hx))
                  (Plot.app (Sheets.legal_V z.toSheets I) hy))
                hF)))
          (plot_proof fun i => fresh_graph a (F i) (k i))

end Ask
